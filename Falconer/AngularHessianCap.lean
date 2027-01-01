import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic

/-! Angular gradient localization on a convex chart. These estimates
do not assume that the scalar distance denominator is differentiable. -/
open Set

namespace Falconer

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- An angular gradient with Hessian close to `-Id` is quantitatively
injective on a convex chart. The gradient can also be any vector-valued
map satisfying the same derivative estimate. -/
theorem angularGradient_lower_bound {S : Set E} (hS : Convex ℝ S)
    {g : E → E} {k : ℝ}
    (hd : ∀ x ∈ S, DifferentiableAt ℝ g x)
    (hH : ∀ x ∈ S, ‖fderiv ℝ g x + ContinuousLinearMap.id ℝ E‖ ≤ k)
    {x y : E} (hx : x ∈ S) (hy : y ∈ S) :
    (1-k) * ‖x-y‖ ≤ ‖g x - g y‖ := by
  let f : E → E := fun z ↦ g z + z
  have hf (z : E) (hz : z ∈ S) : DifferentiableAt ℝ f z :=
    (hd z hz).add differentiableAt_id
  have hdf (z : E) (hz : z ∈ S) : ‖fderiv ℝ f z‖ ≤ k := by
    change ‖fderiv ℝ (fun u ↦ g u + id u) z‖ ≤ k
    rw [fderiv_add (hd z hz) differentiableAt_id, fderiv_id]
    exact hH z hz
  have he := hS.norm_image_sub_le_of_norm_fderiv_le hf hdf hy hx
  have hsplit : x-y = (f x - f y) - (g x - g y) := by dsimp [f]; abel
  have ht := norm_sub_le (f x - f y) (g x - g y)
  rw [← hsplit] at ht
  rw [sub_mul,one_mul]
  linarith

theorem angularGradient_critical_unique {S : Set E} (hS : Convex ℝ S)
    {g : E → E} {k : ℝ} (hk : k < 1)
    (hd : ∀ x ∈ S, DifferentiableAt ℝ g x)
    (hH : ∀ x ∈ S, ‖fderiv ℝ g x + ContinuousLinearMap.id ℝ E‖ ≤ k) :
    InjOn g S := by
  intro x hx y hy hxy
  have h := angularGradient_lower_bound hS hd hH hx hy
  rw [hxy, sub_self, norm_zero] at h
  have hz : ‖x - y‖ = 0 := by
    by_contra hne
    exact (not_lt_of_ge h) (mul_pos (sub_pos.mpr hk) (norm_pos_iff.mpr fun hz ↦ hne (by rw [hz,norm_zero])))
  exact sub_eq_zero.mp (norm_eq_zero.mp hz)

/-- Convert an angular gradient residual at a candidate to a radius about
the known critical point. In applications `a` is the signed displacement
magnitude; it is not the distance denominator. -/
theorem angularGradient_residual_radius {S : Set E} (hS : Convex ℝ S)
    {g : E → E} {k : ℝ} (hk : k < 1)
    (hd : ∀ x ∈ S, DifferentiableAt ℝ g x)
    (hH : ∀ x ∈ S, ‖fderiv ℝ g x + ContinuousLinearMap.id ℝ E‖ ≤ k)
    {x z : E} (hx : x ∈ S) (hz : z ∈ S) (hg : g z = 0)
    {a τ : ℝ} (ha : 0 < a) (hsmall : a * ‖g x‖ ≤ τ) :
    ‖x-z‖ ≤ τ / (a * (1-k)) := by
  apply (le_div_iff₀ (mul_pos ha (sub_pos.mpr hk))).mpr
  have hl := angularGradient_lower_bound hS hd hH hx hz
  rw [hg, sub_zero] at hl
  calc
    ‖x-z‖ * (a * (1-k)) = a * ((1-k) * ‖x-z‖) := by ring
    _ ≤ a * ‖g x‖ := mul_le_mul_of_nonneg_left hl ha.le
    _ ≤ τ := hsmall

/-- A small scaled ambient gradient must lie in one of two charts and,
there, within a quantitative radius of that chart's critical point.
The chart norm comparison is only needed inside the relevant chart. -/
theorem angularGradient_two_cap_residual {V : Type*} {A : Set V}
    (S : Bool → Set E) (hS : ∀ b, Convex ℝ (S b))
    (chart : Bool → E → V) (g : Bool → E → E) (z : Bool → E)
    (hz : ∀ b, z b ∈ S b) (hzero : ∀ b, g b (z b) = 0)
    {k : ℝ} (hk : k < 1)
    (hd : ∀ b, ∀ x ∈ S b, DifferentiableAt ℝ (g b) x)
    (hH : ∀ b, ∀ x ∈ S b, ‖fderiv ℝ (g b) x + ContinuousLinearMap.id ℝ E‖ ≤ k)
    (G : V → ℝ) (M c : ℝ) (hM : 0 ≤ M)
    (hoff : ∀ w ∈ A, (∀ b, w ∉ chart b '' S b) → c ≤ G w)
    (hcompare : ∀ b, ∀ x ∈ S b, ‖g b x‖ ≤ M * G (chart b x))
    {w : V} (hw : w ∈ A) {a τ : ℝ} (ha : 0 < a)
    (hτ : τ < a*c) (hsmall : a * G w ≤ τ) :
    ∃ b x, x ∈ S b ∧ chart b x = w ∧ ‖x - z b‖ ≤ (M*τ) / (a*(1-k)) := by
  classical
  have hh : ∃ b, w ∈ chart b '' S b := by
    by_contra hn
    push_neg at hn
    exact (not_le_of_gt hτ) ((mul_le_mul_of_nonneg_left (hoff w hw hn) ha.le).trans hsmall)
  obtain ⟨b,x,hx,rfl⟩ := hh
  refine ⟨b,x,hx,rfl,angularGradient_residual_radius (hS b) hk (hd b) (hH b)
    hx (hz b) (hzero b) ha ?_⟩
  calc
    a * ‖g b x‖ ≤ a * (M * G (chart b x)) :=
      mul_le_mul_of_nonneg_left (hcompare b x hx) ha.le
    _ = M * (a * G (chart b x)) := by ring
    _ ≤ M * τ := mul_le_mul_of_nonneg_left hsmall hM

end Falconer
