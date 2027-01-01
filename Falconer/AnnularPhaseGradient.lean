import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.Calculus.Deriv.Inv

open scoped InnerProductSpace
namespace Falconer

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

noncomputable def radialNormalize (q : E) : E := ‖q‖⁻¹ • q

noncomputable def angularProjection (q : E) : E →L[ℝ] E :=
  ContinuousLinearMap.id ℝ E - (innerSL ℝ q).smulRight q

theorem hasFDerivAt_radialNormalize_unit (q : E) (hq : ‖q‖ = 1) :
    HasFDerivAt radialNormalize (angularProjection q) q := by
  have hs := (hasStrictFDerivAt_norm_sq q).hasFDerivAt.sqrt (by rw [hq]; norm_num)
  have hn : HasFDerivAt (fun y : E => ‖y‖) (innerSL ℝ q) q := by
    have hh : (1 / (2 * √(‖q‖ ^ 2))) • (2 • innerSL ℝ q) = innerSL ℝ q := by
      ext u
      simp [hq, smul_eq_mul]
    rw [hh] at hs
    simpa [Real.sqrt_sq (norm_nonneg _)] using hs
  have hi := (hasDerivAt_inv (show ‖q‖ ≠ 0 by simp [hq])).comp_hasFDerivAt q hn
  convert hi.smul (hasFDerivAt_id q) using 1
  ext u
  simp [radialNormalize, angularProjection, hq, sub_eq_add_neg, add_comm]

theorem hasFDerivAt_radial_phase_unit {q : E} (hq : ‖q‖ = 1)
    {f : E → ℝ} {df : E →L[ℝ] ℝ} (hf : HasFDerivAt f df q) :
    HasFDerivAt (fun q => f (radialNormalize q)) (df.comp (angularProjection q)) q := by
  have hq' : radialNormalize q = q := by simp [radialNormalize, hq]
  have hf' : HasFDerivAt f df (radialNormalize q) := by rw [hq']; exact hf
  exact hf'.comp q (hasFDerivAt_radialNormalize_unit q hq)

theorem fderiv_radial_phase_on_normal {q : E} (hq : ‖q‖ = 1)
    {f : E → ℝ} (hf : DifferentiableAt ℝ f q) :
    fderiv ℝ (fun q => f (radialNormalize q)) q q = 0 := by
  rw [(hasFDerivAt_radial_phase_unit hq hf.hasFDerivAt).fderiv]
  simp [angularProjection, real_inner_self_eq_norm_sq, hq]

/-- The ambient Riesz representative of a radial phase derivative is tangent. -/
theorem radial_phase_gradient_tangent [CompleteSpace E] {q : E} (hq : ‖q‖ = 1)
    {f : E → ℝ} (hf : DifferentiableAt ℝ f q) :
    ⟪(InnerProductSpace.toDual ℝ E).symm
      (fderiv ℝ (fun q => f (radialNormalize q)) q), q⟫_ℝ = 0 := by
  rw [InnerProductSpace.toDual_symm_apply]
  exact fderiv_radial_phase_on_normal hq hf

/-- The flat phase has ambient angular gradient equal to tangential projection
of the spatial vector. -/
theorem flat_radial_phase_gradient [CompleteSpace E] {q : E} (hq : ‖q‖ = 1)
    (z : E) :
    (InnerProductSpace.toDual ℝ E).symm
      (fderiv ℝ (fun p => ⟪z, radialNormalize p⟫_ℝ) q) =
      z - ⟪z, q⟫_ℝ • q := by
  apply ext_inner_right ℝ
  intro u
  rw [InnerProductSpace.toDual_symm_apply]
  have hd := hasFDerivAt_radial_phase_unit hq ((innerSL ℝ z).hasFDerivAt (x := q))
  change fderiv ℝ (fun p => innerSL ℝ z (radialNormalize p)) q u = _
  rw [hd.fderiv]
  simp [angularProjection, inner_sub_right, inner_sub_left, real_inner_smul_right,
    real_inner_smul_left, mul_comm]

end Falconer
