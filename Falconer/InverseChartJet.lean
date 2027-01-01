import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic

namespace Falconer

open ContinuousLinearMap

/-- The fiber inverse has a controlled norm when a lower bound for the flat
fiber derivative dominates the operator error of the perturbed derivative. -/
theorem norm_inverse_le_of_flat_lower
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : E ≃L[ℝ] F) (L₀ : E →L[ℝ] F) (c ε : ℝ)
    (hsmall : ε < c) (hclose : ‖(L : E →L[ℝ] F) - L₀‖ ≤ ε)
    (hflat : ∀ x, c * ‖x‖ ≤ ‖L₀ x‖) :
    ‖(L.symm : F →L[ℝ] E)‖ ≤ (c - ε)⁻¹ := by
  apply opNorm_le_bound _ (inv_nonneg.mpr (sub_pos.mpr hsmall).le)
  intro y
  let x := L.symm y
  have hg : ‖L x - L₀ x‖ ≤ ε * ‖x‖ :=
    ((L : E →L[ℝ] F) - L₀).le_of_opNorm_le hclose x
  have ht := norm_sub_norm_le (L₀ x) (L x)
  rw [norm_sub_rev] at ht
  have h : (c - ε) * ‖x‖ ≤ ‖y‖ := by
    have he : L x = y := L.apply_symm_apply y
    rw [he] at ht hg
    linarith [hflat x]
  rw [inv_mul_eq_div]
  exact (le_div_iff₀ (sub_pos.mpr hsmall)).mpr (by simpa only [mul_comm] using h)

/-- A quantitative bound on the first inverse derivative against a flat
comparison. The operator identity is valid without any smoothness claim. -/
theorem norm_inverse_sub_inverse_le
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L L₀ : E ≃L[ℝ] F) :
    ‖(L.symm : F →L[ℝ] E) - (L₀.symm : F →L[ℝ] E)‖ ≤
      ‖(L.symm : F →L[ℝ] E)‖ *
        (‖(L : E →L[ℝ] F) - (L₀ : E →L[ℝ] F)‖ * ‖(L₀.symm : F →L[ℝ] E)‖) := by
  let A : F →L[ℝ] E := L.symm
  let B : F →L[ℝ] E := L₀.symm
  let D : E →L[ℝ] F := (L₀ : E →L[ℝ] F) - (L : E →L[ℝ] F)
  have he : A - B = A.comp (D.comp B) := by
    ext y
    change L.symm y - L₀.symm y = L.symm (L₀ (L₀.symm y) - L (L₀.symm y))
    rw [L₀.apply_symm_apply, map_sub, L.symm_apply_apply]
  change ‖A - B‖ ≤ ‖A‖ * (‖(L : E →L[ℝ] F) - (L₀ : E →L[ℝ] F)‖ * ‖B‖)
  rw [he]
  refine (A.opNorm_comp_le _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
  simpa only [D, norm_sub_rev] using D.opNorm_comp_le B

end Falconer
