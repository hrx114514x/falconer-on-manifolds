import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

/-! Outer contact estimate: annular source mass and reverse-pin cap mass have
complementary powers. The curved two-cap incidence bound remains an explicit
geometric input. The reverse pin law is restricted, never normalized. -/
open Set MeasureTheory
open scoped ENNReal BigOperators
namespace Falconer
namespace RadialOuterContact

theorem complementary_powers (R q u v w e l : ℝ) (hR : 0 < R) :
    ENNReal.ofReal (R ^ (-q*(v-w)+e)) * ENNReal.ofReal (R ^ (-q*(w-u)+l)) =
      ENNReal.ofReal (R ^ (-q*(v-u)+e+l)) := by
  rw [← ENNReal.ofReal_mul (by positivity), ← Real.rpow_add hR]
  congr 1
  congr 1
  ring

theorem inner_power (R q u v e l : ℝ) (hR : 1 ≤ R) (he : 0 ≤ e) :
    ENNReal.ofReal (R ^ (-q*(v-u)+l)) ≤
      ENNReal.ofReal (R ^ (-q*(v-u)+e+l)) := by
  apply ENNReal.ofReal_le_ofReal
  apply Real.rpow_le_rpow_of_exponent_le hR
  linarith

variable {P X : Type*} [MeasurableSpace P] [MeasurableSpace X]

/-- One annulus: Tonelli and the pointwise cap bound give a product of the
entire source annulus mass and the unnormalized reverse pin bound. -/
theorem annulus_mean (ν : Measure P) [SFinite ν] (ρ : Measure X) [SFinite ρ]
    (A : Set (P × X)) (hA : MeasurableSet A)
    (C : Set X) (hC : MeasurableSet C) (b : ℝ≥0∞)
    (hcap : ∀ y ∈ C, ν ((fun p => (p,y)) ⁻¹' A) ≤ b) :
    (ν.prod ρ) (A ∩ Prod.snd ⁻¹' C) ≤ b * ρ C := by
  have hB := hA.inter (measurable_snd hC)
  rw [Measure.prod_apply_symm hB]
  calc
    _ ≤ ∫⁻ y, C.indicator (fun _ => b) y ∂ρ := by
      apply lintegral_mono
      intro y
      by_cases hy : y ∈ C
      · rw [indicator_of_mem hy]
        exact (measure_mono (fun _ hx => hx.1)).trans (hcap y hy)
      · rw [indicator_of_not_mem hy]
        have he : (fun p : P => (p,y)) ⁻¹' (A ∩ Prod.snd ⁻¹' C) = ∅ := by
          ext p
          simp [hy]
        change ν ((fun p : P => (p,y)) ⁻¹' (A ∩ Prod.snd ⁻¹' C)) ≤ 0
        rw [he, measure_empty]
    _ = _ := by rw [lintegral_indicator_const hC]

/-- A finite collection of annuli plus a final innermost ball covers the
source law. No disjointness, below-resolution cap estimate, or measurable
choice of witnesses is required. -/
theorem outer_mean (ν : Measure P) [SFinite ν] (ρ : Measure X) [SFinite ρ]
    {I : Type*} (s : Finset I) (C : I → Set X) (hC : ∀ i, MeasurableSet (C i))
    (B : Set X) (hB : MeasurableSet B)
    (A : Set (P × X)) (hA : MeasurableSet A)
    (hcover : A ⊆ Prod.snd ⁻¹' (B ∪ ⋃ i ∈ s, C i))
    (b a : I → ℝ≥0∞) (K : ℝ≥0∞)
    (hcap : ∀ i ∈ s, ∀ y ∈ C i, ν ((fun p => (p,y)) ⁻¹' A) ≤ b i)
    (hmass : ∀ i ∈ s, ρ (C i) ≤ a i)
    (hprod : ∀ i ∈ s, b i * a i ≤ K)
    (hν : ν univ ≤ 1) (hinner : ρ B ≤ K) :
    ∫⁻ p, ρ (Prod.mk p ⁻¹' A) ∂ν ≤ (↑s.card+1) * K := by
  rw [← Measure.prod_apply hA]
  have hsub : A ⊆ (A ∩ Prod.snd ⁻¹' B) ∪ ⋃ i ∈ s, A ∩ Prod.snd ⁻¹' C i := by
    intro p hp
    have hc := hcover hp
    change p.2 ∈ B ∪ ⋃ i ∈ s, C i at hc
    rcases hc with hb | hc
    · exact Or.inl ⟨hp,hb⟩
    · obtain ⟨i,hi,hp'⟩ := mem_iUnion₂.mp hc
      exact Or.inr (mem_iUnion₂.mpr ⟨i,hi,hp,hp'⟩)
  have hfirst : (ν.prod ρ) (A ∩ Prod.snd ⁻¹' B) ≤ K := by
    apply (annulus_mean ν ρ A hA B hB 1 (fun _ _ => (measure_mono (subset_univ _)).trans hν)).trans
    simpa using hinner
  have hrest : (ν.prod ρ) (⋃ i ∈ s, A ∩ Prod.snd ⁻¹' C i) ≤ ↑s.card * K := by
    apply (measure_biUnion_finset_le s _).trans
    calc
      _ ≤ ∑ _i ∈ s, K := Finset.sum_le_sum fun i hi =>
        (annulus_mean ν ρ A hA (C i) (hC i) (b i) (hcap i hi)).trans
          ((mul_le_mul_left' (hmass i hi) _).trans (hprod i hi))
      _ = _ := by simp [nsmul_eq_mul]
  calc
    _ ≤ _ := measure_mono hsub
    _ ≤ (ν.prod ρ) (A ∩ Prod.snd ⁻¹' B) + (ν.prod ρ) (⋃ i ∈ s, A ∩ Prod.snd ⁻¹' C i) := measure_union_le _ _
    _ ≤ K + ↑s.card * K := add_le_add hfirst hrest
    _ = _ := by rw [add_mul, one_mul, add_comm]

/-- Substitute the manuscript's complementary powers, including the
finest ball with no reverse cap penalty. -/
theorem outer_power_mean (ν : Measure P) [SFinite ν] (ρ : Measure X) [SFinite ρ]
    {I : Type*} (s : Finset I) (C : I → Set X) (hC : ∀ i, MeasurableSet (C i))
    (B : Set X) (hB : MeasurableSet B)
    (A : Set (P × X)) (hA : MeasurableSet A)
    (hcover : A ⊆ Prod.snd ⁻¹' (B ∪ ⋃ i ∈ s, C i))
    (R q u v e l : ℝ) (hR : 1 ≤ R) (he : 0 ≤ e) (w : I → ℝ)
    (hcap : ∀ i ∈ s, ∀ y ∈ C i, ν ((fun p => (p,y)) ⁻¹' A) ≤
      ENNReal.ofReal (R ^ (-q*(v-w i)+e)))
    (hmass : ∀ i ∈ s, ρ (C i) ≤ ENNReal.ofReal (R ^ (-q*(w i-u)+l)))
    (hν : ν univ ≤ 1) (hinner : ρ B ≤ ENNReal.ofReal (R ^ (-q*(v-u)+l))) :
    ∫⁻ p, ρ (Prod.mk p ⁻¹' A) ∂ν ≤
      (↑s.card+1) * ENNReal.ofReal (R ^ (-q*(v-u)+e+l)) := by
  refine outer_mean ν ρ s C hC B hB A hA hcover _ _ _ hcap hmass ?_ hν ?_
  · intro i hi
    exact le_of_eq (complementary_powers R q u v (w i) e l (by linarith))
  · exact hinner.trans (inner_power R q u v e l hR he)

/-- Markov on the original pin fibre, for any measurable score. -/
theorem fibre_markov (ν : Measure P) {f : P → ℝ≥0∞} (hf : Measurable f)
    {T ε : ℝ≥0∞} (hT : T ≠ 0) (hTf : T ≠ ⊤)
    (hmean : ∫⁻ p, f p ∂ν ≤ T*ε) : ν {p | T < f p} ≤ ε := by
  apply (ENNReal.mul_le_mul_left hT hTf).mp
  exact (mul_le_mul_left' (measure_mono (show {p | T < f p} ⊆ {p | T ≤ f p} from
    fun p hp => show T ≤ f p from le_of_lt (show T < f p from hp))) T).trans ((mul_meas_ge_le_lintegral hf T).trans hmean)

/-- Integrate each fibre deletion against original witness mass, not the
number of parents or a reciprocal witness-class mass. -/
theorem original_pair_markov (ρ : Measure X) (ν : Measure P) [SFinite ν]
    (Γ : Set (X × P)) (hΓ : MeasurableSet Γ) (f : X × P → ℝ≥0∞) (hf : Measurable f)
    {T ε : ℝ≥0∞} (hT : T ≠ 0) (hTf : T ≠ ⊤)
    (hmean : ∀ᵐ z ∂ρ, ∫⁻ p, f (z,p) ∂ν.restrict (Prod.mk z ⁻¹' Γ) ≤ T*ε) :
    (ρ.prod ν) (Γ ∩ {zp | T < f zp}) ≤ ε * ρ univ := by
  rw [Measure.prod_apply (hΓ.inter (measurableSet_lt measurable_const hf))]
  calc
    _ ≤ ∫⁻ _ : X, ε ∂ρ := by
      apply lintegral_mono_ae
      filter_upwards [hmean] with z hz
      have hF : Measurable (fun p => f (z,p)) := hf.comp measurable_prodMk_left
      have hD : MeasurableSet {p | T < f (z,p)} := measurableSet_lt measurable_const hF
      have hb := fibre_markov (ν.restrict (Prod.mk z ⁻¹' Γ)) hF hT hTf hz
      rw [Measure.restrict_apply hD] at hb
      simpa only [preimage_inter, inter_comm] using hb
    _ = _ := lintegral_const _

/-- Explicit angular contact score against a fixed entire conditional source
law (e.g. the original mass in a parent divided by its total mass). -/
theorem contact_score_measurable {E : Type*} [MeasurableSpace E]
    [PseudoMetricSpace E] [BorelSpace E] [SecondCountableTopology E]
    (ρ : Measure X) [SFinite ρ] (π : P × X → E) (hπ : Measurable π) (r : ℝ) :
    Measurable (fun zp : X × P => ρ {y | dist (π (zp.2,zp.1)) (π (zp.2,y)) ≤ r}) := by
  let A : Set ((X × P) × X) := {t | dist (π (t.1.2,t.1.1)) (π (t.1.2,t.2)) ≤ r}
  have hdist : Measurable (fun t : (X × P) × X => dist (π (t.1.2,t.1.1)) (π (t.1.2,t.2))) :=
    (hπ.comp (measurable_fst.snd.prodMk measurable_fst.fst)).dist
      (hπ.comp (measurable_fst.snd.prodMk measurable_snd))
  have hA : MeasurableSet A := measurableSet_le hdist measurable_const
  exact measurable_measure_prodMk_left hA

/-- A power-small pair deletion when the dyadic annulus count and losses
fit the reserved margin. The numerical inequality is independent of geometry. -/
theorem outer_threshold_payment (R q u v e l θ n : ℝ) (hR : 1 ≤ R)
    (hcount : n ≤ R ^ (θ/2-e-l)) :
    ENNReal.ofReal n * ENNReal.ofReal (R ^ (-q*(v-u)+e+l)) ≤
      ENNReal.ofReal (R ^ (-q*(v-u)+θ)) * ENNReal.ofReal (R ^ (-θ/2)) := by
  have hpos : 0 < R := by linarith
  calc
    _ ≤ ENNReal.ofReal (R ^ (θ/2-e-l)) * ENNReal.ofReal (R ^ (-q*(v-u)+e+l)) :=
      mul_le_mul_right' (ENNReal.ofReal_le_ofReal hcount) _
    _ = _ := by
      rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
        ← Real.rpow_add hpos, ← Real.rpow_add hpos]
      congr 1
      congr 1
      ring

/-- The actual angular score on a full parent: apply the annular estimate
to the same parent law and the same reverse fibre, not conditional on the
witness class. The measurable relation includes membership in the parent. -/
theorem actual_outer_score_mean {E : Type*} [MeasurableSpace E]
    [PseudoMetricSpace E] [BorelSpace E] [SecondCountableTopology E]
    (ν : Measure P) [SFinite ν] (ρ : Measure X) [SFinite ρ]
    (π : P × X → E) (hπ : Measurable π) (r : ℝ) (z : X)
    (Q : Set X) (hQ : MeasurableSet Q)
    {I : Type*} (s : Finset I) (C : I → Set X) (hC : ∀ i, MeasurableSet (C i))
    (B : Set X) (hB : MeasurableSet B) (hcover : Q ⊆ B ∪ ⋃ i ∈ s, C i)
    (R q u v e l : ℝ) (hR : 1 ≤ R) (he : 0 ≤ e) (w : I → ℝ)
    (hcap : ∀ i ∈ s, ∀ y ∈ C i, ν {p | y ∈ Q ∧ dist (π (p,z)) (π (p,y)) ≤ r} ≤
      ENNReal.ofReal (R ^ (-q*(v-w i)+e)))
    (hmass : ∀ i ∈ s, ρ (C i) ≤ ENNReal.ofReal (R ^ (-q*(w i-u)+l)))
    (hν : ν univ ≤ 1) (hinner : ρ B ≤ ENNReal.ofReal (R ^ (-q*(v-u)+l))) :
    ∫⁻ p, ρ {y | y ∈ Q ∧ dist (π (p,z)) (π (p,y)) ≤ r} ∂ν ≤
      (↑s.card+1) * ENNReal.ofReal (R ^ (-q*(v-u)+e+l)) := by
  let A : Set (P × X) := {py | py.2 ∈ Q ∧ dist (π (py.1,z)) (π py) ≤ r}
  have hd : Measurable (fun p : P × X => dist (π (p.1,z)) (π p)) :=
    (hπ.comp (measurable_fst.prodMk measurable_const)).dist hπ
  have hA : MeasurableSet A := (measurable_snd hQ).inter (measurableSet_le hd measurable_const)
  exact outer_power_mean ν ρ s C hC B hB A hA (fun _ hp => hcover hp.1)
    R q u v e l hR he w hcap hmass hν hinner

/-- End-to-end outer contact payment on an original witness class. Every
witness is integrated against its own reverse fibre of the original pin law.
The conditional source measure may contain additional non-witness mass. -/
theorem actual_outer_pair_payment {E : Type*} [MeasurableSpace E]
    [PseudoMetricSpace E] [BorelSpace E] [SecondCountableTopology E]
    (μ : Measure X) (ν : Measure P) [SFinite ν] (ρ : Measure X) [SFinite ρ]
    (Γ : Set (X × P)) (hΓ : MeasurableSet Γ)
    (π : P × X → E) (hπ : Measurable π) (r : ℝ)
    (Q : Set X) (hQ : MeasurableSet Q)
    {I : Type*} (s : Finset I) (C : X → I → Set X) (B : X → Set X)
    (R q u v e l θ : ℝ) (hR : 1 ≤ R) (he : 0 ≤ e) (w : I → ℝ)
    (hcount : (s.card : ℝ)+1 ≤ R ^ (θ/2-e-l)) (hν : ν univ ≤ 1)
    (hdata : ∀ᵐ z ∂μ,
      (∀ i, MeasurableSet (C z i)) ∧ MeasurableSet (B z) ∧
      (Q ⊆ B z ∪ ⋃ i ∈ s, C z i) ∧
      (∀ i ∈ s, ∀ y ∈ C z i, (ν.restrict (Prod.mk z ⁻¹' Γ))
        {p | y ∈ Q ∧ dist (π (p,z)) (π (p,y)) ≤ r} ≤ ENNReal.ofReal (R ^ (-q*(v-w i)+e))) ∧
      (∀ i ∈ s, ρ (C z i) ≤ ENNReal.ofReal (R ^ (-q*(w i-u)+l))) ∧
      (ρ (B z) ≤ ENNReal.ofReal (R ^ (-q*(v-u)+l)))) :
    (μ.prod ν) (Γ ∩ {zp | ENNReal.ofReal (R ^ (-q*(v-u)+θ)) <
        ρ {y | y ∈ Q ∧ dist (π (zp.2,zp.1)) (π (zp.2,y)) ≤ r}}) ≤
      ENNReal.ofReal (R ^ (-θ/2)) * μ univ := by
  let A : Set ((X × P) × X) := {t | t.2 ∈ Q ∧
    dist (π (t.1.2,t.1.1)) (π (t.1.2,t.2)) ≤ r}
  have hdist : Measurable (fun t : (X × P) × X => dist (π (t.1.2,t.1.1)) (π (t.1.2,t.2))) :=
    (hπ.comp (measurable_fst.snd.prodMk measurable_fst.fst)).dist
      (hπ.comp (measurable_fst.snd.prodMk measurable_snd))
  have hA : MeasurableSet A := (measurable_snd hQ).inter (measurableSet_le hdist measurable_const)
  have hF : Measurable (fun zp : X × P => ρ {y | y ∈ Q ∧ dist (π (zp.2,zp.1)) (π (zp.2,y)) ≤ r}) :=
    measurable_measure_prodMk_left hA
  apply original_pair_markov μ ν Γ hΓ _ hF
  · exact ne_of_gt (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos (by linarith) _))
  · exact ENNReal.ofReal_ne_top
  · filter_upwards [hdata] with z hz
    obtain ⟨hC,hB,hcover,hcap,hmass,hinner⟩ := hz
    have hν' : (ν.restrict (Prod.mk z ⁻¹' Γ)) univ ≤ 1 :=
      (Measure.restrict_apply_le _ _).trans hν
    apply (actual_outer_score_mean _ ρ π hπ r z Q hQ s (C z) hC (B z) hB hcover
      R q u v e l hR he w hcap hmass hν' hinner).trans
    have hn : ENNReal.ofReal ((s.card : ℝ)+1) = (s.card : ℝ≥0∞)+1 := by
      rw [ENNReal.ofReal_add (by positivity) (by norm_num)]
      simp
    rw [← hn]
    exact outer_threshold_payment R q u v e l θ _ hR hcount

end RadialOuterContact
end Falconer
