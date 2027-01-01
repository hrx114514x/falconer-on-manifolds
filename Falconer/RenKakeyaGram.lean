import Falconer.RenKakeyaScale
import Falconer.RenGramWitness

/-! Match the Kakeya weight exactly to the already verified Gram witness,
and express the final valid-cube count using one maximum-degree bound. -/
namespace Falconer
noncomputable section
open Set MeasureTheory Metric
open scoped ENNReal RealInnerProductSpace BigOperators
open Classical

variable {d m j : ℕ} {ι : Type} [Fintype ι]

theorem renKakeyaWedge_eq_gram (w : Fin m → RenKakeyaSpace d) :
    renKakeyaWedge w = ENNReal.ofReal (Real.sqrt (renGram w).det) := rfl

theorem renKakeyaWedge_lower_of_gram (w : Fin m → RenKakeyaSpace d)
    (Δ : ℝ) (hΔ : 0 ≤ Δ) (hgram : Δ^2 ≤ (renGram w).det) :
    ENNReal.ofReal Δ ≤ renKakeyaWedge w := by
  rw [renKakeyaWedge_eq_gram]
  apply ENNReal.ofReal_le_ofReal
  simpa only [Real.sqrt_sq hΔ] using (Real.sqrt_le_sqrt hgram)

theorem renKakeyaWedge_signed (w : Fin m → RenKakeyaSpace d) (s : Fin m → ℝ)
    (hs : ∀ i, s i = 1 ∨ s i = -1) :
    renKakeyaWedge (fun i => s i • w i) = renKakeyaWedge w := by
  simp only [renKakeyaWedge_eq_gram,renGram_det_signed w s hs]

theorem renKakeyaWedge_orthonormal (w : Fin m → RenKakeyaSpace d)
    (h : Pairwise fun i j => ⟪w i,w j⟫ = 0) (hw : ∀ i, ‖w i‖ = 1) :
    renKakeyaWedge w = 1 := by
  rw [renKakeyaWedge_eq_gram,renGram_orthogonal_diag h,Matrix.det_diagonal]
  simp [hw]

/-- Two orthogonal unit families have exactly unit wedge weight, so
the m=2 denominator is one as expected. -/
theorem renKakeyaWedge_two_smoke (w : Fin 2 → RenKakeyaSpace d)
    (h : ⟪w 0,w 1⟫ = 0) (hw : ∀ i, ‖w i‖ = 1) :
    renKakeyaWedge w = 1 ∧ renKakeyaExponent 2 = 1 := by
  constructor
  · apply renKakeyaWedge_orthonormal _ _ hw
    intro i j hij
    fin_cases i <;> fin_cases j
    · exact (hij rfl).elim
    · exact h
    · rw [real_inner_comm]; exact h
    · exact (hij rfl).elim
  · norm_num [renKakeyaExponent]

/-- The exact stable Gram lower bound gives a usable unsquared weight
without assuming an oriented wedge map or an additional Lipschitz bound. -/
theorem renKakeyaWedge_stable_lower (v w : Fin m → RenKakeyaSpace d) (r B η : ℝ)
    (hr : 0 < r) (hB : 0 < B) (hη : 0 ≤ η)
    (hsize : ∀ i, ‖v i‖ ≤ B)
    (hav : ∀ i, ∀ u ∈ Submodule.span ℝ (v '' Set.Iio i), r ≤ ‖v i-u‖)
    (hw : ∀ i, ‖w i‖ ≤ 1) (herr : ∀ i, ‖renUnit (v i)-w i‖ ≤ η)
    (hsmall : (m.factorial:ℝ)*(m:ℝ)*(2*η) ≤ (r/B)^(2*m)/2) :
    ENNReal.ofReal ((r/B)^m/2) ≤ renKakeyaWedge w := by
  apply renKakeyaWedge_lower_of_gram _ _ (by positivity)
  apply le_trans _ (renGram_unit_stable_lower v w r B η hr hB hη hsize hav hw herr hsmall)
  have he : (r/B)^(2*m) = ((r/B)^m)^2 := by rw [Nat.mul_comm 2 m,pow_mul]
  rw [he]
  nlinarith [sq_nonneg ((r/B)^m)]

theorem renKakeyaCard_product_bound (T : Fin m → Finset ι) (hm : 2 ≤ m)
    (M : ℕ) (hM : ∀ i, (T i).card ≤ M) :
    (∏ i, ((T i).card:ℝ≥0∞)^(renKakeyaExponent m)) ≤
      (M:ℝ≥0∞)^((m:ℝ)/((m:ℝ)-1)) := by
  calc
    _ ≤ ∏ _i : Fin m, (M:ℝ≥0∞)^(renKakeyaExponent m) :=
      Finset.prod_le_prod' fun i _ =>
        ENNReal.rpow_le_rpow (by exact_mod_cast hM i) (renKakeyaExponent_pos hm).le
    _ = _ := by
      simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin]
      rw [← ENNReal.rpow_natCast,← ENNReal.rpow_mul]
      congr 1
      unfold renKakeyaExponent
      ring

namespace FrostmanCube

/-- Valid-cell counting in exactly the form needed after the bush
multiplicity bound. The only deep premise is the unit Kakeya bound,
while the supplied transverse determinant lower bound is unsquared
by the checked Gram-to-wedge lemma. -/
theorem renKakeya_count_of_gram_unit_CV (C : FrostmanCube d)
    (P : Finset (GridLeaf d j))
    (T : Fin m → Finset ι) (a w : ι → RenKakeyaSpace d)
    (hw : ∀ t, ‖w t‖ = 1) (hm : 2 ≤ m) (L : ℝ) (hL : 0 < L)
    (Δ : ℝ) (hΔ : 0 < Δ) (K : ℝ≥0∞)
    (hCV : renCarberyValdimarssonUnitBound d m K)
    (M : ℕ) (hM : ∀ i, (T i).card ≤ M)
    (hhit : ∀ p ∈ P, ∃ f : Fin m → ι,
      (∀ i, f i ∈ T i) ∧
      (∀ i, (C.renKakeyaCube p ∩
        renAnchorTube (w (f i)) (a (f i)) (L*(C.side/2^j))).Nonempty) ∧
      Δ^2 ≤ (renGram (fun i => w (f i))).det) :
    (P.card:ℝ≥0∞) ≤
      (K*ENNReal.ofReal (L+Real.sqrt d)^d*(M:ℝ≥0∞)^((m:ℝ)/((m:ℝ)-1))) /
        (ENNReal.ofReal Δ)^(renKakeyaExponent m) := by
  have hpow0 : 0 < (ENNReal.ofReal Δ)^(renKakeyaExponent m) :=
    ENNReal.rpow_pos (ENNReal.ofReal_pos.mpr hΔ) ENNReal.ofReal_ne_top
  have hpowf : (ENNReal.ofReal Δ)^(renKakeyaExponent m) ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg (renKakeyaExponent_pos hm).le ENNReal.ofReal_ne_top
  apply (ENNReal.le_div_iff_mul_le (Or.inl hpow0.ne') (Or.inl hpowf)).mpr
  apply (C.renKakeya_count_of_CV P T a w hw hm L hL (ENNReal.ofReal Δ) K
    (renCarberyValdimarsson_rescale d m K hCV) ?_).trans
    (mul_le_mul_left' (renKakeyaCard_product_bound T hm M hM) _)
  intro p hp
  obtain ⟨f,hf,hfhit,hgram⟩ := hhit p hp
  exact ⟨f,hf,hfhit,renKakeyaWedge_lower_of_gram _ Δ hΔ.le hgram⟩

end FrostmanCube
end
end Falconer
