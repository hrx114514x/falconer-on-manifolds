import Falconer.RenSliceGrowthHook
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

/-! Finite weighted version of Ren Lemma 2.22 for q=2, applied to
occupied-cell products. All labels are actual finite subsets, and the
selected overlap family retains a quantitative portion of the weight. -/
open Set Finset MeasureTheory
open scoped BigOperators ENNReal
namespace Falconer
noncomputable section

variable {α : Type*} [DecidableEq α]

private theorem renOverlap_sum_indicator (U V : Finset α) (hV : V ⊆ U) :
    (∑ x ∈ U, if x ∈ V then (1:ℝ) else 0) = V.card := by
  rw [← Finset.sum_filter]
  simp [filter_mem_eq_inter,Finset.inter_eq_right.mpr hV]

private theorem renOverlap_inter_indicator (U V W : Finset α) (hV : V ⊆ U) :
    (∑ x ∈ U, if x ∈ V then (if x ∈ W then (1:ℝ) else 0) else 0) = (V∩W).card := by
  have he (x : α) : (if x ∈ V then (if x ∈ W then (1:ℝ) else 0) else 0) =
      (if x ∈ V∩W then 1 else 0) := by
    by_cases hx : x ∈ V <;> by_cases hy : x ∈ W <;> simp [hx,hy]
  simp_rw [he]
  exact renOverlap_sum_indicator U (V∩W) (inter_subset_left.trans hV)

/-- Two independent labels have average overlap at least the square
of the lower density times the ambient cardinal. -/
theorem renOverlap_weighted_average (U : Finset α) (T : Finset (Finset α))
    (w : Finset α → ℝ) (ρ : ℝ) (hρ : 0 ≤ ρ)
    (hU : U.Nonempty) (hw : ∀ V∈T, 0 ≤ w V)
    (hsum : ∑ V ∈ T, w V = 1)
    (hsub : ∀ V∈T, V ⊆ U)
    (hcard : ∀ V∈T, ρ*(U.card:ℝ) ≤ V.card) :
    ρ^2*(U.card:ℝ) ≤ ∑ V ∈ T, ∑ W ∈ T, w V*w W*((V∩W).card:ℝ) := by
  classical
  let m (x : α) := ∑ V ∈ T, (if x ∈ V then w V else 0)
  have hmn (x : α) : 0 ≤ m x := by
    apply sum_nonneg
    intro V hV
    by_cases hx : x ∈ V <;> simp [hx,hw V hV]
  have hm : ρ*(U.card:ℝ) ≤ ∑ x ∈ U, m x := by
    have he : (∑ x ∈ U, m x) = ∑ V ∈ T, w V*(V.card:ℝ) := by
      unfold m
      rw [Finset.sum_comm]
      apply sum_congr rfl
      intro V hV
      rw [← renOverlap_sum_indicator U V (hsub V hV),Finset.mul_sum]
      apply sum_congr rfl
      intro x hx
      by_cases h : x ∈ V <;> simp [h]
    rw [he]
    calc
      ρ*(U.card:ℝ) = (∑ V ∈ T, w V)*(ρ*(U.card:ℝ)) := by rw [hsum,one_mul]
      _ = ∑ V ∈ T, w V*(ρ*(U.card:ℝ)) := by rw [Finset.sum_mul]
      _ ≤ _ := sum_le_sum fun V hV => mul_le_mul_of_nonneg_left (hcard V hV) (hw V hV)
  have he : (∑ V ∈ T, ∑ W ∈ T, w V*w W*((V∩W).card:ℝ)) =
      ∑ x ∈ U, (m x)^2 := by
    calc
      _ = ∑ V ∈ T, ∑ W ∈ T, ∑ x ∈ U,
          (w V*w W)*(if x ∈ V then (if x ∈ W then (1:ℝ) else 0) else 0) := by
        apply sum_congr rfl
        intro V hV
        apply sum_congr rfl
        intro W hW
        rw [← Finset.mul_sum,renOverlap_inter_indicator U V W (hsub V hV)]
      _ = ∑ V ∈ T, ∑ x ∈ U, ∑ W ∈ T,
          (w V*w W)*(if x ∈ V then (if x ∈ W then (1:ℝ) else 0) else 0) := by
        apply sum_congr rfl
        intro V hV
        exact Finset.sum_comm
      _ = ∑ x ∈ U, ∑ V ∈ T, ∑ W ∈ T,
          (w V*w W)*(if x ∈ V then (if x ∈ W then (1:ℝ) else 0) else 0) := Finset.sum_comm
      _ = _ := by
        apply sum_congr rfl
        intro x hx
        unfold m
        rw [pow_two,Finset.sum_mul]
        apply sum_congr rfl
        intro V hV
        rw [Finset.mul_sum]
        apply sum_congr rfl
        intro W hW
        by_cases ha : x ∈ V <;> by_cases hb : x ∈ W <;> simp [ha,hb]
  rw [he]
  -- Sum of squares of deviations, avoiding a division by the cardinal.
  have hs : 0 ≤ ∑ x ∈ U, (m x-ρ)^2 := sum_nonneg fun x _ => sq_nonneg _
  have hsq : (∑ x ∈ U, (m x-ρ)^2) =
      (∑ x ∈ U, m x^2) - 2*ρ*(∑ x ∈ U, m x) + U.card*ρ^2 := by
    have hterm (x : α) : (m x-ρ)^2 = m x^2 - (2*ρ)*m x + ρ^2 := by ring
    simp_rw [hterm]
    simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum,Finset.sum_const, nsmul_eq_mul]
  rw [hsq] at hs
  nlinarith [mul_le_mul_of_nonneg_left hm (by positivity : 0 ≤ 2*ρ)]

/-- A single positive-weight label can be fixed so the set of other
labels with large overlap carries at least half the squared density. -/
theorem renOverlap_weighted_selected (U : Finset α) (T : Finset (Finset α))
    (w : Finset α → ℝ) (ρ : ℝ) (hρ : 0 ≤ ρ) (hρ₁ : ρ ≤ 1)
    (hU : U.Nonempty) (hw : ∀ V∈T, 0 ≤ w V)
    (hsum : ∑ V ∈ T, w V = 1)
    (hsub : ∀ V∈T, V ⊆ U)
    (hcard : ∀ V∈T, ρ*(U.card:ℝ) ≤ V.card) :
    ∃ V ∈ T, 0 < w V ∧
      ρ^2/2 ≤ ∑ W ∈ T.filter (fun W => (ρ^2/2)*(U.card:ℝ) ≤ (V∩W).card), w W := by
  classical
  let A (V : Finset α) := ∑ W ∈ T, w W*((V∩W).card:ℝ)
  have havg := renOverlap_weighted_average U T w ρ hρ hU hw hsum hsub hcard
  have hh : ρ^2*(U.card:ℝ) ≤ ∑ V ∈ T, w V * A V := by
    simpa only [A,Finset.mul_sum,mul_assoc] using havg
  have hrow : ∃ V∈T, 0 < w V ∧ ρ^2*(U.card:ℝ) ≤ A V := by
    by_contra! hn
    have hT : ∃ V∈T, 0 < w V := by
      by_contra! hn'
      have hzero : ∑ V ∈ T, w V ≤ 0 := by
        simpa using (Finset.sum_nonpos fun V hV => hn' V hV)
      linarith
    obtain ⟨V,hV,hVw⟩ := hT
    have hlt := sum_lt_sum (s:=T) (f:=fun W => w W * A W)
      (g:=fun W => w W*(ρ^2*(U.card:ℝ))) (fun W hW => by
      by_cases hpos : 0 < w W
      · exact mul_le_mul_of_nonneg_left (hn W hW hpos).le (hw W hW)
      · have hz : w W = 0 := le_antisymm (not_lt.mp hpos) (hw W hW)
        simp [hz]) ⟨V,hV,mul_lt_mul_of_pos_left (hn V hV hVw) hVw⟩
    rw [← Finset.sum_mul,hsum,one_mul] at hlt
    linarith
  obtain ⟨V,hV,hVw,hVA⟩ := hrow
  let G := T.filter (fun W => (ρ^2/2)*(U.card:ℝ) ≤ (V∩W).card)
  have hsplit : A V = (∑ W ∈ G, w W*((V∩W).card:ℝ))+
      ∑ W ∈ T.filter (fun W => W ∉ G), w W*((V∩W).card:ℝ) := by
    unfold A
    rw [← Finset.sum_filter_add_sum_filter_not T (fun W => W ∈ G)]
    congr 1
    have hG : T.filter (fun W => W ∈ G) = G := by
      ext W; simp [G]
    rw [hG]
  have hGle : (∑ W ∈ G, w W) ≤ 1 := by
    rw [← hsum]
    exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun W hWT _ => hw W hWT)
  have hB := calc
    (∑ W ∈ T.filter (fun W => W ∉ G), w W) ≤ ∑ W ∈ T, w W :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun W hWT _ => hw W hWT)
    _ = 1 := hsum
  have hbound (W : Finset α) (hW : W ∈ G) : (w W)*((V∩W).card:ℝ) ≤ w W*U.card := by
    have hs := card_le_card (inter_subset_left.trans (hsub V hV) : V∩W ⊆ U)
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast hs) (hw W (mem_filter.mp hW).1)
  have hboundB (W : Finset α) (hW : W ∈ T.filter (fun W => W ∉ G)) :
      (w W)*((V∩W).card:ℝ) ≤ w W*((ρ^2/2)*(U.card:ℝ)) := by
    have hle : ¬ (ρ^2/2)*(U.card:ℝ) ≤ (V∩W).card := by
      intro he
      exact (mem_filter.mp hW).2 (mem_filter.mpr ⟨(mem_filter.mp hW).1,he⟩)
    exact mul_le_mul_of_nonneg_left (not_le.mp hle).le (hw W (mem_filter.mp hW).1)
  have hA : A V ≤ (∑ W ∈ G, w W)*(U.card:ℝ) + (ρ^2/2)*(U.card:ℝ) := by
    rw [hsplit]
    apply add_le_add
    · rw [Finset.sum_mul]; exact sum_le_sum hbound
    · calc
        _ ≤ ∑ W ∈ T.filter (fun W => W ∉ G), w W*((ρ^2/2)*(U.card:ℝ)) := sum_le_sum hboundB
        _ = (∑ W ∈ T.filter (fun W => W ∉ G), w W)*((ρ^2/2)*(U.card:ℝ)) := by rw [Finset.sum_mul]
        _ ≤ 1*((ρ^2/2)*(U.card:ℝ)) := mul_le_mul_of_nonneg_right hB (by positivity)
        _ = _ := one_mul _
  refine ⟨V,hV,hVw,?_⟩
  have hUpos : 0 < (U.card:ℝ) := by exact_mod_cast card_pos.mpr hU
  change ρ^2/2 ≤ ∑ W ∈ G, w W
  apply (mul_le_mul_right hUpos).mp
  linarith

end
end Falconer
