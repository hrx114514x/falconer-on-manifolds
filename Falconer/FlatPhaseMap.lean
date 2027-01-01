import Falconer.CommonPhase
import Mathlib.Analysis.InnerProductSpace.LinearMap

namespace Falconer
open scoped InnerProductSpace
open Set

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

noncomputable def flatPhaseMap (e : V) : V →L[ℝ] ℝ × V :=
  (innerSL ℝ e).prod (ContinuousLinearMap.id ℝ V -
    (ContinuousLinearMap.smulRight (innerSL ℝ e) e))

theorem flatPhaseMap_apply (e h : V) :
    flatPhaseMap e h = (⟪h,e⟫_ℝ, h - ⟪h,e⟫_ℝ • e) := by
  simp [flatPhaseMap, real_inner_comm]

theorem flatPhaseMap_bound_below (e : V) (he : ‖e‖ = 1) (h : V) :
    (1/2 : ℝ) * ‖h‖ ≤ ‖flatPhaseMap e h‖ := by
  rw [flatPhaseMap_apply, Prod.norm_def]
  have hd : h = ⟪h,e⟫_ℝ • e + (h - ⟪h,e⟫_ℝ • e) := by abel
  have hsum := norm_add_le (⟪h,e⟫_ℝ • e) (h - ⟪h,e⟫_ℝ • e)
  rw [← hd, norm_smul, he, mul_one] at hsum
  linarith [le_max_left ‖⟪h,e⟫_ℝ‖ ‖h - ⟪h,e⟫_ℝ • e‖,
    le_max_right ‖⟪h,e⟫_ℝ‖ ‖h - ⟪h,e⟫_ℝ • e‖]

/-- A spatial derivative error of at most one quarter gives inverse
Lipschitz constant four for the scalar-angular phase chart. -/
theorem dist_le_four_mul_dist_of_phase_derivative_close
    (e : V) (he : ‖e‖ = 1) {U : Set V} (hU : Convex ℝ U)
    {F : V → ℝ × V} {DF : V → V →L[ℝ] ℝ × V}
    (hd : ∀ x ∈ U, HasFDerivWithinAt F (DF x) U x)
    (hc : ∀ x ∈ U, ‖DF x - flatPhaseMap e‖ ≤ (1/4 : ℝ))
    {x y : V} (hx : x ∈ U) (hy : y ∈ U) :
    dist x y ≤ 4 * dist (F x) (F y) := by
  have hb := (distance_bounds_of_derivative_perturbation hU (flatPhaseMap e)
    (1/2) (1/4) hd hc (flatPhaseMap_bound_below e he) hy hx).1
  rw [dist_eq_norm, dist_eq_norm]
  linarith

end Falconer
