import Mathlib.Data.Finset.Card
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.Tactic

/-! Finite exhaustion and weighted bad-event accounting. The existence
of a good subpiece of every large residual is an explicit deep input. -/
namespace Falconer
open Set MeasureTheory
open scoped ENNReal BigOperators
noncomputable section
variable {X Ω : Type*} [DecidableEq X]

/-- A maximal family of pairwise disjoint nonempty good pieces exhausts
all but the prescribed residual cardinal, by strict cardinal induction. -/
theorem renExhaustion (T : Finset X) (Q : Finset X → Prop) (η : ℝ)
    (hweak : ∀ F ⊆ T, η*(T.card:ℝ) < F.card →
      ∃ G ⊆ F, G.Nonempty ∧ Q G) :
    ∃ P : Finset (Finset X),
      (∀ G ∈ P, G ⊆ T ∧ G.Nonempty ∧ Q G) ∧
      (∀ G ∈ P, ∀ H ∈ P, G ≠ H → Disjoint G H) ∧
      ((T \ P.biUnion id).card:ℝ) ≤ η*T.card := by
  classical
  have aux : ∀ n : ℕ, ∀ F ⊆ T, F.card = n →
      ∃ P : Finset (Finset X),
      (∀ G ∈ P, G ⊆ F ∧ G.Nonempty ∧ Q G) ∧
      (∀ G ∈ P, ∀ H ∈ P, G ≠ H → Disjoint G H) ∧
      ((F \ P.biUnion id).card:ℝ) ≤ η*T.card := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro F hF hn
      by_cases hsmall : (F.card:ℝ) ≤ η*T.card
      · exact ⟨∅,by simp,by simp,by simpa using hsmall⟩
      obtain ⟨G,hGF,hG,hQ⟩ := hweak F hF (lt_of_not_ge hsmall)
      have hss : F \ G ⊂ F := Finset.ssubset_iff_subset_ne.mpr
        ⟨Finset.sdiff_subset,by
          intro he
          obtain ⟨x,hx⟩ := hG
          have hxd : x ∈ F \ G := by rw [he]; exact hGF hx
          exact (Finset.mem_sdiff.mp hxd).2 hx⟩
      obtain ⟨P,hP,hdis,hle⟩ := ih (F \ G).card (by rw [← hn]; exact Finset.card_lt_card hss)
        (F \ G) (Finset.sdiff_subset.trans hF) rfl
      refine ⟨insert G P,?_,?_,?_⟩
      · intro H hH
        rcases Finset.mem_insert.mp hH with rfl | hH
        · exact ⟨hGF,hG,hQ⟩
        · exact ⟨(hP H hH).1.trans Finset.sdiff_subset,(hP H hH).2⟩
      · intro H hH J hJ hne
        rcases Finset.mem_insert.mp hH with hh | hH
        · subst H
          rcases Finset.mem_insert.mp hJ with hj | hJ
          · subst J; exact (hne rfl).elim
          · exact Finset.disjoint_left.mpr fun x hx hx' =>
              (Finset.mem_sdiff.mp ((hP J hJ).1 hx')).2 hx
        · rcases Finset.mem_insert.mp hJ with hj | hJ
          · subst J
            exact Finset.disjoint_left.mpr fun x hx hx' =>
              (Finset.mem_sdiff.mp ((hP H hH).1 hx)).2 hx'
          · exact hdis H hH J hJ hne
      · have he : F \ (insert G P).biUnion id = (F \ G) \ P.biUnion id := by
          ext x; simp [and_assoc,not_or]
        rw [he]
        exact hle
  exact aux T.card T Subset.rfl rfl

/-- Total sizes of disjoint good pieces do not exceed original cardinal. -/
theorem renExhaustion_card_bound (T : Finset X) (P : Finset (Finset X))
    (hsub : ∀ G ∈ P, G ⊆ T)
    (hdis : ∀ G ∈ P, ∀ H ∈ P, G ≠ H → Disjoint G H) :
    (∑ G ∈ P, G.card) ≤ T.card := by
  classical
  rw [← Finset.card_biUnion (fun a ha b hb hne => hdis a ha b hb hne)]
  apply Finset.card_le_card
  intro x hx
  obtain ⟨G,hG,hxG⟩ := Finset.mem_biUnion.mp hx
  exact hsub G hG hxG

/-- True bad event weight counts entire pieces with their original
cardinal, not the number of pieces. -/
def renExhaustion_badWeight (P : Finset (Finset X)) (D : Finset X → Set Ω) (ω : Ω) : ℝ≥0∞ :=
  ∑ G ∈ P, (D G).indicator (fun _ => (G.card:ℝ≥0∞)) ω

theorem renExhaustion_badWeight_markov [MeasurableSpace Ω]
    (T : Finset X) (P : Finset (Finset X)) (D : Finset X → Set Ω)
    (μ : Measure Ω) (β γ : ℝ≥0∞)
    (hsub : ∀ G ∈ P, G ⊆ T)
    (hdis : ∀ G ∈ P, ∀ H ∈ P, G ≠ H → Disjoint G H)
    (hm : ∀ G ∈ P, MeasurableSet (D G)) (hbad : ∀ G ∈ P, μ (D G) ≤ β) :
    (γ*T.card) * μ {ω | γ*T.card ≤ renExhaustion_badWeight P D ω} ≤
      β*T.card := by
  have hmeas : Measurable (renExhaustion_badWeight P D) :=
    Finset.measurable_sum P (fun G hG => measurable_const.indicator (hm G hG))
  calc
    _ ≤ ∫⁻ ω, renExhaustion_badWeight P D ω ∂μ := mul_meas_ge_le_lintegral hmeas _
    _ = ∑ G ∈ P, (G.card:ℝ≥0∞)*μ (D G) := by
      unfold renExhaustion_badWeight
      rw [lintegral_finset_sum P (fun G hG => measurable_const.indicator (hm G hG))]
      apply Finset.sum_congr rfl
      intro G hG
      rw [lintegral_indicator_const (hm G hG)]
    _ ≤ ∑ G ∈ P, (G.card:ℝ≥0∞)*β :=
      Finset.sum_le_sum fun G hG => mul_le_mul_left' (hbad G hG) _
    _ = β*(∑ G ∈ P, (G.card:ℝ≥0∞)) := by rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intros; ac_rfl
    _ ≤ _ := by
      apply mul_le_mul_left'
      exact_mod_cast renExhaustion_card_bound T P hsub hdis

open Classical in
/-- If a large original witness loses at most the residual and the
weight of bad pieces, the sum of its intersections with the good
pieces is correspondingly large. -/
theorem renExhaustion_witness (T W : Finset X) (P : Finset (Finset X))
    (D : Finset X → Set Ω) (ω : Ω) {α η γ : ℝ}
    (hW : W ⊆ T) (hw : α*(T.card:ℝ) ≤ W.card)
    (hres : ((T \ P.biUnion id).card:ℝ) ≤ η*T.card)
    (hbad : (∑ G ∈ P.filter (fun G => ω ∈ D G), (G.card:ℝ)) ≤ γ*T.card) :
    (α-η-γ)*(T.card:ℝ) ≤
      ∑ G ∈ P.filter (fun G => ω ∉ D G), ((W ∩ G).card:ℝ) := by
  classical
  let Pgood := P.filter (fun G => ω ∉ D G)
  let Pbad := P.filter (fun G => ω ∈ D G)
  have hcov : W ⊆ ((T \ P.biUnion id) ∪ Pbad.biUnion id) ∪ Pgood.biUnion (fun G => W ∩ G) := by
    intro x hx
    by_cases hxU : x ∈ P.biUnion id
    · obtain ⟨G,hG,hxG⟩ := Finset.mem_biUnion.mp hxU
      by_cases hb : ω ∈ D G
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨G,Finset.mem_filter.mpr ⟨hG,hb⟩,hxG⟩))
      · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨G,Finset.mem_filter.mpr ⟨hG,hb⟩,Finset.mem_inter.mpr ⟨hx,hxG⟩⟩)
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hW hx,hxU⟩))
  have hc := (Finset.card_le_card hcov).trans (Finset.card_union_le _ _)
  have h₁ := Finset.card_union_le (T \ P.biUnion id) (Pbad.biUnion id)
  have h₂ : (Pbad.biUnion id).card ≤ ∑ G ∈ Pbad, G.card := Finset.card_biUnion_le
  have h₃ : (Pgood.biUnion (fun G => W ∩ G)).card ≤ ∑ G ∈ Pgood, (W ∩ G).card := Finset.card_biUnion_le
  have hr : (W.card:ℝ) ≤ ((T \ P.biUnion id).card:ℝ) +
      (∑ G ∈ Pbad, (G.card:ℝ)) + (∑ G ∈ Pgood, ((W ∩ G).card:ℝ)) := by
    exact_mod_cast hc.trans (Nat.add_le_add (h₁.trans (Nat.add_le_add_left h₂ _)) h₃)
  change (α-η-γ)*(T.card:ℝ) ≤ ∑ G ∈ Pgood, ((W ∩ G).card:ℝ)
  change (∑ G ∈ Pbad, (G.card:ℝ)) ≤ γ*T.card at hbad
  linarith
open Classical in
theorem renExhaustion_badWeight_eq (P : Finset (Finset X)) (D : Finset X → Set Ω) (ω : Ω) :
    renExhaustion_badWeight P D ω =
      ENNReal.ofReal (∑ G ∈ P.filter (fun G => ω ∈ D G), (G.card:ℝ)) := by
  unfold renExhaustion_badWeight
  rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => Nat.cast_nonneg _)]
  simp_rw [ENNReal.ofReal_natCast]
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro G hG
  simp [Set.indicator]

open Classical in
/-- Formal exhaustion: a single measurable exceptional set controls all
large finite witnesses by an original-cardinality weighted Markov bound.
The deep weak gain survives as exactly the large-residual input. -/
theorem renExhaustion_actual [MeasurableSpace Ω]
    (T : Finset X) (hT : T.Nonempty) (D : Finset X → Set Ω)
    (μ : Measure Ω) (β : ℝ≥0∞) {η γ : ℝ} (hγ : 0 < γ)
    (hweak : ∀ F ⊆ T, η*(T.card:ℝ) < F.card →
      ∃ G ⊆ F, G.Nonempty ∧ MeasurableSet (D G) ∧ μ (D G) ≤ β) :
    ∃ P : Finset (Finset X), ∃ E : Set Ω, MeasurableSet E ∧
      μ E ≤ β / ENNReal.ofReal γ ∧
      (∀ G ∈ P, G ⊆ T ∧ G.Nonempty ∧ MeasurableSet (D G) ∧ μ (D G) ≤ β) ∧
      (∀ G ∈ P, ∀ H ∈ P, G ≠ H → Disjoint G H) ∧
      ((T \ P.biUnion id).card:ℝ) ≤ η*T.card ∧
      ∀ ω ∉ E, ∀ W ⊆ T, ∀ α : ℝ, α*(T.card:ℝ) ≤ W.card →
      (α-η-γ)*(T.card:ℝ) ≤ ∑ G ∈ P.filter (fun G => ω ∉ D G), ((W ∩ G).card:ℝ) := by
  classical
  obtain ⟨P,hsub,hdis,hres⟩ := renExhaustion T
    (fun G => MeasurableSet (D G) ∧ μ (D G) ≤ β) η hweak
  let E := {ω | ENNReal.ofReal γ * (T.card:ℝ≥0∞) ≤ renExhaustion_badWeight P D ω}
  have hmeas : Measurable (renExhaustion_badWeight P D) :=
    Finset.measurable_sum P (fun G hG => measurable_const.indicator (hsub G hG).2.2.1)
  have hm := renExhaustion_badWeight_markov T P D μ β (ENNReal.ofReal γ)
    (fun G hG => (hsub G hG).1) hdis
    (fun G hG => (hsub G hG).2.2.1) (fun G hG => (hsub G hG).2.2.2)
  have hcard : (T.card:ℝ≥0∞) ≠ 0 := by exact_mod_cast hT.card_ne_zero
  have hm' : (ENNReal.ofReal γ * μ E) * T.card ≤ β*T.card := by
    simpa [E,mul_assoc,mul_comm,mul_left_comm] using hm
  have hm'' := (ENNReal.mul_le_mul_right hcard (by simp)).mp hm'
  have hμ : μ E ≤ β / ENNReal.ofReal γ :=
    (ENNReal.le_div_iff_mul_le (Or.inl (by positivity)) (Or.inl ENNReal.ofReal_ne_top)).mpr
      (by simpa [mul_comm] using hm'')
  refine ⟨P,E,measurableSet_le measurable_const hmeas,hμ,hsub,hdis,hres,?_⟩
  intro ω hω W hW α hα
  apply renExhaustion_witness T W P D ω hW hα hres
  have hlt : renExhaustion_badWeight P D ω < ENNReal.ofReal γ * (T.card:ℝ≥0∞) :=
    lt_of_not_ge hω
  rw [renExhaustion_badWeight_eq,← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul hγ.le] at hlt
  exact ((ENNReal.ofReal_lt_ofReal_iff (by positivity : 0 < γ*(T.card:ℝ))).mp hlt).le

end
end Falconer
