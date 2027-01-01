import Falconer.MetricAngularFootprint
import Falconer.AnnularPhaseGradient

/-! Quantitative C¹ criterion for injectivity of the normalized footprint. -/
open scoped InnerProductSpace
open Set
namespace Falconer

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem angular_footprint_fderiv_error_bound {c : E → ℝ} {p : E}
    (hc : DifferentiableAt ℝ c p) :
    ‖fderiv ℝ (fun x ↦ c x • x - x) p‖ ≤
      |c p - 1| + ‖p‖ * ‖fderiv ℝ c p‖ := by
  have h := ((hc.hasFDerivAt.sub (hasFDerivAt_const (1 : ℝ) p)).smul
    (hasFDerivAt_id p))
  change HasFDerivAt (fun x ↦ (c x - 1) • x) _ p at h
  have he : (fun x ↦ (c x - 1) • x) = fun x ↦ c x • x - x := by
    funext x
    simp [sub_smul]
  rw [← he, h.fderiv]
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro v
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.zero_apply, sub_zero, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.id_apply, ContinuousLinearMap.smulRight_apply]
  calc
    _ ≤ |c p - 1| * ‖v‖ + |fderiv ℝ c p v| * ‖p‖ := by
      simpa only [norm_smul, Real.norm_eq_abs, add_comm] using norm_add_le
        ((c p - 1) • v) (fderiv ℝ c p v • p)
    _ ≤ (|c p - 1| + ‖p‖ * ‖fderiv ℝ c p‖) * ‖v‖ := by
      rw [add_mul]
      apply add_le_add_left
      rw [mul_comm _ ‖p‖, mul_assoc]
      exact mul_le_mul_of_nonneg_left
        (by simpa only [Real.norm_eq_abs] using (fderiv ℝ c p).le_opNorm v) (norm_nonneg _)

theorem angular_footprint_injOn_of_scalar_bounds {S : Set E} (hS : Convex ℝ S)
    {c : E → ℝ} {k : ℝ} (hk : k < 1)
    (hc : ∀ p ∈ S, DifferentiableAt ℝ c p)
    (hbound : ∀ p ∈ S, |c p - 1| + ‖p‖ * ‖fderiv ℝ c p‖ ≤ k) :
    InjOn (fun p ↦ c p • p) S := by
  apply angular_footprint_injOn_of_derivative_error hS hk
  · intro p hp
    exact ((hc p hp).smul differentiableAt_id).sub differentiableAt_id
  · intro p hp
    exact (angular_footprint_fderiv_error_bound (hc p hp)).trans (hbound p hp)

/-- Quantitative lower Lipschitz bound, including the case of distinct
feet with unit normal directions depending on the physical position. -/
theorem angular_footprint_lower_bound {S : Set E} (hS : Convex ℝ S) {c : E → ℝ}
    {k : ℝ} (hc : ∀ p ∈ S, DifferentiableAt ℝ c p)
    (hbound : ∀ p ∈ S, |c p - 1| + ‖p‖ * ‖fderiv ℝ c p‖ ≤ k)
    {x y : E} (hx : x ∈ S) (hy : y ∈ S) :
    (1 - k) * ‖x-y‖ ≤ ‖c x • x - c y • y‖ := by
  let f : E → E := fun z ↦ c z • z - z
  have hd (z : E) (hz : z ∈ S) : DifferentiableAt ℝ f z :=
    ((hc z hz).smul differentiableAt_id).sub differentiableAt_id
  have hk (z : E) (hz : z ∈ S) : ‖fderiv ℝ f z‖ ≤ k :=
    (angular_footprint_fderiv_error_bound (hc z hz)).trans (hbound z hz)
  have he := hS.norm_image_sub_le_of_norm_fderiv_le hd hk hy hx
  have hsplit : x-y = (c x • x - c y • y) - (f x - f y) := by dsimp [f]; abel
  have ht := norm_sub_le (c x • x - c y • y) (f x - f y)
  rw [← hsplit] at ht
  rw [sub_mul,one_mul]
  linarith

theorem inner_fderiv_radialNormalize_unit_of_orthogonal {a p : E}
    (ha : ‖a‖ = 1) (hp : ⟪p,a⟫_ℝ = 0) (v : E) :
    ⟪p,fderiv ℝ radialNormalize a v⟫_ℝ = ⟪p,v⟫_ℝ := by
  rw [(hasFDerivAt_radialNormalize_unit a ha).fderiv]
  simp [angularProjection, inner_sub_right, real_inner_smul_right, hp]

theorem radialNormalize_pos_smul_eq {r : ℝ} (hr : 0 < r) (q : E) :
    radialNormalize (r • q) = radialNormalize q := by
  simp only [radialNormalize, norm_smul, Real.norm_eq_abs, abs_of_pos hr,
    mul_inv_rev, smul_smul, mul_assoc, inv_mul_cancel₀ hr.ne', mul_one]

/-- At nonunit directions the normalized angular covector carries precisely
the reciprocal radial factor; its radial component vanishes. -/
theorem inner_fderiv_radialNormalize_of_orthogonal {a p : E}
    (ha : a ≠ 0) (hp : ⟪p,radialNormalize a⟫_ℝ = 0) (v : E) :
    ⟪p,fderiv ℝ radialNormalize a v⟫_ℝ = ‖a‖⁻¹ * ⟪p,v⟫_ℝ := by
  let L : E →L[ℝ] E := ‖a‖⁻¹ • ContinuousLinearMap.id ℝ E
  have hL : L a = radialNormalize a := rfl
  have ha1 : ‖radialNormalize a‖ = 1 := by
    rw [radialNormalize, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr ha)
  have hd := hasFDerivAt_radialNormalize_unit (radialNormalize a) ha1
  have hd' : HasFDerivAt radialNormalize (angularProjection (radialNormalize a)) (L a) :=
    hL.symm ▸ hd
  have hcomp := hd'.comp a L.hasFDerivAt
  have he : radialNormalize ∘ L = (radialNormalize : E → E) := by
    funext x
    exact radialNormalize_pos_smul_eq (inv_pos.mpr (norm_pos_iff.mpr ha)) x
  rw [he] at hcomp
  rw [hcomp.fderiv]
  simp [L, angularProjection, inner_sub_right, real_inner_smul_right, hp]

end Falconer
