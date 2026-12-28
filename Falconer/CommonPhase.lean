import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.Linarith

/-!
# Differential identities for a candidate common phase

These lemmas check the unit-gradient differentiation and phase-along-ray
identities in the common-phase section of the manuscript. They do not construct
the phase, prove common parameter existence, or give a stationary-phase estimate.
-/

open Filter Set
open scoped Topology

namespace Falconer

/-- Differentiating the unit gradient identity in a fixed real inner-product
fiber gives orthogonality to the parameter derivative of the gradient. -/
theorem unit_field_parameter_derivative_orthogonal
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {g : ℝ → V} {v : V} {ω : ℝ} (hd : HasDerivAt g v ω)
    (hunit : (fun t => ‖g t‖ ^ 2) =ᶠ[𝓝 ω] (fun _ => (1 : ℝ))) :
    @inner ℝ V _ (g ω) v = 0 := by
  have h := hd.norm_sq.congr_of_eventuallyEq hunit.symm
  have hz := h.unique (hasDerivAt_const (x := ω) (c := (1 : ℝ)))
  linarith

/-- A phase whose tangential derivative has norm at most one along a
unit-speed segment changes by no more than the length parameter. -/
theorem phase_change_le_segment_length
    {φ dφ : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hderiv : ∀ t ∈ Icc a b, HasDerivAt φ (dφ t) t)
    (hunit : ∀ t ∈ Icc a b, |dφ t| ≤ 1) :
    |φ b - φ a| ≤ b - a := by
  have h := norm_image_sub_le_of_norm_deriv_le_segment'
    (fun t ht => (hderiv t ht).hasDerivWithinAt)
    (fun t ht => (show ‖dφ t‖ ≤ (1 : ℝ) from hunit t (Ico_subset_Icc_self ht)))
    b (right_mem_Icc.mpr hab)
  simpa only [Real.norm_eq_abs, one_mul] using h

/-- A transported angular differential with zero derivative along a joining
ray has the same value at both endpoints. -/
theorem transported_angular_differential_eq
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {B : ℝ → V} {a b : ℝ} (hab : a ≤ b)
    (hderiv : ∀ t ∈ Icc a b, HasDerivAt B 0 t) :
    B b = B a := by
  have h := norm_image_sub_le_of_norm_deriv_le_segment'
    (fun t ht => (hderiv t ht).hasDerivWithinAt)
    (fun _ _ => (show ‖(0 : V)‖ ≤ (0 : ℝ) by simp))
    b (right_mem_Icc.mpr hab)
  have hz : ‖B b - B a‖ = 0 := le_antisymm (by simpa using h) (norm_nonneg _)
  exact sub_eq_zero.mp (norm_eq_zero.mp hz)

/-- Integrating derivative one along the oriented ray gives the positive
distance phase, whenever the ray's endpoint parameter is its length. -/
theorem phase_change_eq_of_unit_speed_calibration
    {φ : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hderiv : ∀ t ∈ Icc a b, HasDerivAt φ 1 t) :
    φ b - φ a = b - a := by
  have hg : ∀ t ∈ Icc a b, HasDerivAt (fun u => φ u - u) 0 t := by
    intro t ht
    simpa using (hderiv t ht).sub (hasDerivAt_id t)
  have h := transported_angular_differential_eq hab hg
  linarith

/-- A small derivative perturbation of a uniformly bounded-below linear map
has quantitative distance bounds on a convex patch. -/
theorem distance_bounds_of_derivative_perturbation
    {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] {U : Set V} (hU : Convex ℝ U)
    {F : V → W} {DF : V → V →L[ℝ] W} (L : V →L[ℝ] W) (c ε : ℝ)
    (hderiv : ∀ x ∈ U, HasFDerivWithinAt F (DF x) U x)
    (hclose : ∀ x ∈ U, ‖DF x - L‖ ≤ ε)
    (hbelow : ∀ w, c * ‖w‖ ≤ ‖L w‖) {x y : V} (hx : x ∈ U) (hy : y ∈ U) :
    (c - ε) * ‖y - x‖ ≤ ‖F y - F x‖ ∧
      ‖F y - F x‖ ≤ (‖L‖ + ε) * ‖y - x‖ := by
  have herr := hU.norm_image_sub_le_of_norm_hasFDerivWithin_le' hderiv hclose hx hy
  have hupper := norm_sub_norm_le (F y - F x) (L (y - x))
  have hlower := norm_sub_norm_le (L (y - x)) (F y - F x)
  rw [norm_sub_rev (L (y - x)) (F y - F x)] at hlower
  constructor
  · linarith [hbelow (y - x)]
  · linarith [L.le_opNorm (y - x)]

/-- In particular, the perturbation is injective below the linear lower bound. -/
theorem injOn_of_derivative_perturbation
    {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] {U : Set V} (hU : Convex ℝ U)
    {F : V → W} {DF : V → V →L[ℝ] W} (L : V →L[ℝ] W) {c ε : ℝ} (hε : ε < c)
    (hderiv : ∀ x ∈ U, HasFDerivWithinAt F (DF x) U x)
    (hclose : ∀ x ∈ U, ‖DF x - L‖ ≤ ε)
    (hbelow : ∀ w, c * ‖w‖ ≤ ‖L w‖) : Set.InjOn F U := by
  intro x hx y hy heq
  by_contra hxy
  have hp := mul_pos (sub_pos.mpr hε) (norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hxy)))
  have h := (distance_bounds_of_derivative_perturbation hU L c ε hderiv hclose hbelow hx hy).1
  rw [heq, sub_self, norm_zero] at h
  exact (not_le_of_gt hp) h

end Falconer
