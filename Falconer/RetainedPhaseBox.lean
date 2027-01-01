import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Operator.LinearIsometry
import Mathlib.Tactic

/-! A retained phase box controls spatial diameter on a convex parent
as soon as the phase map's differential is uniformly close to the flat isometry. -/

namespace Falconer

variable {E F : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The phase map has a global inverse-distance bound on the convex parent.
No existence of an inverse nor membership of an image segment is needed. -/
theorem retainedPhase_inverse_dist
    {f : E → F} {S : Set E} (L : E →ₗᵢ[ℝ] F)
    (hS : Convex ℝ S) (hd : ∀ x ∈ S, DifferentiableAt ℝ f x)
    (hc : ∀ x ∈ S, ‖fderiv ℝ f x - L.toContinuousLinearMap‖ ≤ (1 : ℝ) / 2)
    {x y : E} (hx : x ∈ S) (hy : y ∈ S) :
    dist x y ≤ 2 * dist (f x) (f y) := by
  have h := Convex.norm_image_sub_le_of_norm_fderiv_le' hd hc hS hy hx
  have ht := norm_sub_le (f x - f y)
    ((f x - f y) - L.toContinuousLinearMap (x - y))
  rw [sub_sub_cancel] at ht
  change ‖L (x - y)‖ ≤ _ at ht
  rw [L.norm_map] at ht
  rw [dist_eq_norm, dist_eq_norm]
  linarith

/-- The product phase map uses the max norm, so the inverse-distance
hypothesis of the retained graph degree bound has constant two. -/
theorem retainedPhase_pair_inverse_dist {D : Type*}
    (point : D → E) {S : Set E} (L : E →ₗᵢ[ℝ] (ℝ × F))
    (φ : E → ℝ) (B : E → F) (hS : Convex ℝ S) (hp : ∀ d, point d ∈ S)
    (hd : ∀ x ∈ S, DifferentiableAt ℝ (fun z => (φ z, B z)) x)
    (hc : ∀ x ∈ S,
      ‖fderiv ℝ (fun z => (φ z, B z)) x - L.toContinuousLinearMap‖ ≤ (1 : ℝ) / 2)
    (b b' : D) :
    dist (point b) (point b') ≤ 2 *
      dist (φ (point b), B (point b)) (φ (point b'), B (point b')) :=
  retainedPhase_inverse_dist L hS hd hc (hp b) (hp b')

/-- Two actual preimages of a common shifted phase box of radius τ are at
distance at most 4τ. The scalar center need not be near any unshifted phase. -/
theorem retainedPhase_shifted_box_diameter
    {φ : E → ℝ} {B : E → F} {S : Set E} (L : E →ₗᵢ[ℝ] (ℝ × F))
    (hS : Convex ℝ S)
    (hd : ∀ x ∈ S, DifferentiableAt ℝ (fun z => (φ z, B z)) x)
    (hc : ∀ x ∈ S,
      ‖fderiv ℝ (fun z => (φ z, B z)) x - L.toContinuousLinearMap‖ ≤ (1 : ℝ) / 2)
    {x y : E} (hx : x ∈ S) (hy : y ∈ S) {a τ : ℝ} {b : F}
    (hxφ : |φ x - a| ≤ τ) (hyφ : |φ y - a| ≤ τ)
    (hxB : dist (B x) b ≤ τ) (hyB : dist (B y) b ≤ τ) :
    dist x y ≤ 4 * τ := by
  have hx' : dist (φ x, B x) (a, b) ≤ τ := by
    rw [Prod.dist_eq, max_le_iff, Real.dist_eq]
    exact ⟨hxφ, hxB⟩
  have hy' : dist (φ y, B y) (a, b) ≤ τ := by
    rw [Prod.dist_eq, max_le_iff, Real.dist_eq]
    exact ⟨hyφ, hyB⟩
  have ht := dist_triangle (φ x, B x) (a, b) (φ y, B y)
  rw [dist_comm (a, b) (φ y, B y)] at ht
  have h := retainedPhase_inverse_dist L hS hd hc hx hy
  linarith

end Falconer
