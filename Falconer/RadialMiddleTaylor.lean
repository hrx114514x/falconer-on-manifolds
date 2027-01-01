import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Normed.Operator.ContinuousLinearMap
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

/-! Middle contact geometry: two Taylor estimates use one common witness.
The curved direction map, Taylor remainder and transverse singular value
are explicit geometric inputs. No straight-tube incidence gain is assumed
or proved in this module. -/

namespace Falconer
open scoped InnerProductSpace

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Orthogonal component in the hyperplane perpendicular to a unit direction. -/
def radialMiddlePerp (e v : E) : E := v - ⟪e,v⟫_ℝ • e

theorem radialMiddlePerp_inner (e v : E) (he : ‖e‖ = 1) :
    ⟪e, radialMiddlePerp e v⟫_ℝ = 0 := by
  rw [radialMiddlePerp, inner_sub_right, real_inner_smul_right,
    real_inner_self_eq_norm_sq, he]
  ring

theorem radialMiddlePerp_sub (e v w : E) :
    radialMiddlePerp e (v-w) = radialMiddlePerp e v - radialMiddlePerp e w := by
  simp only [radialMiddlePerp, inner_sub_right, sub_smul]
  abel

theorem radialMiddlePerp_smul (e v : E) (a : ℝ) :
    radialMiddlePerp e (a • v) = a • radialMiddlePerp e v := by
  simp only [radialMiddlePerp, real_inner_smul_right, smul_sub, mul_smul]

theorem radialMiddlePerp_map_eq (e v : E) (D : E →L[ℝ] F) (hker : D e = 0) :
    D (radialMiddlePerp e v) = D v := by
  simp [radialMiddlePerp, hker]

/-- A transverse lower singular-value bound plus annihilation of the
direction controls the projection of any vector, not merely a transverse
one. -/
theorem radialMiddlePerp_le (D : E →L[ℝ] F) (e : E) (he : ‖e‖ = 1)
    (hker : D e = 0) {k : ℝ}
    (htrans : ∀ v, ⟪e,v⟫_ℝ = 0 → k * ‖v‖ ≤ ‖D v‖) (v : E) :
    k * ‖radialMiddlePerp e v‖ ≤ ‖D v‖ := by
  simpa only [radialMiddlePerp_map_eq e v D hker] using
    htrans (radialMiddlePerp e v) (radialMiddlePerp_inner e v he)

/-- Subtracting Taylor expansions about the same witness cancels the
constant direction and leaves precisely the linearized difference. -/
theorem radialMiddleTaylor_difference (f : E → F) (D : E →L[ℝ] F)
    (z₀ z z' : E) {a b c : ℝ}
    (hz : ‖f z - f z₀ - D (z-z₀)‖ ≤ a)
    (hz' : ‖f z' - f z₀ - D (z'-z₀)‖ ≤ b)
    (hclose : ‖f z - f z'‖ ≤ c) :
    ‖D (z-z')‖ ≤ c + a + b := by
  let r := f z - f z₀ - D (z-z₀)
  let r' := f z' - f z₀ - D (z'-z₀)
  have heq : D (z-z') = f z - f z' - r + r' := by
    dsimp [r, r']
    simp only [map_sub]
    abel
  rw [heq]
  calc
    _ ≤ ‖f z - f z' - r‖ + ‖r'‖ := norm_add_le _ _
    _ ≤ (‖f z - f z'‖ + ‖r‖) + ‖r'‖ :=
      add_le_add_right (norm_sub_le _ _) _
    _ ≤ c + a + b := add_le_add (add_le_add hclose hz) hz'

theorem radialMiddleTaylor_projection (f : E → F) (D : E →L[ℝ] F)
    (e z₀ z z' : E) (he : ‖e‖ = 1) (hker : D e = 0)
    {k a b c : ℝ} (hk : 0 < k)
    (htrans : ∀ v, ⟪e,v⟫_ℝ = 0 → k * ‖v‖ ≤ ‖D v‖)
    (hz : ‖f z - f z₀ - D (z-z₀)‖ ≤ a)
    (hz' : ‖f z' - f z₀ - D (z'-z₀)‖ ≤ b)
    (hclose : ‖f z - f z'‖ ≤ c) :
    ‖radialMiddlePerp e (z-z')‖ ≤ (c+a+b)/k := by
  apply (le_div_iff₀ hk).2
  rw [mul_comm]
  exact (radialMiddlePerp_le D e he hker htrans _).trans
    (radialMiddleTaylor_difference f D z₀ z z' hz hz' hclose)

/-- The strict contact margin ensures the quadratic Taylor remainder
does not enlarge the target angular scale. -/
theorem radialMiddleTaylor_power (R A B : ℝ) (hR : 1 ≤ R) (hmargin : B ≤ 2*A) :
    R^(-2*A) ≤ R^(-B) :=
  Real.rpow_le_rpow_of_exponent_le hR (by linarith)

theorem radialMiddleTaylor_projection_scale (f : E → F) (D : E →L[ℝ] F)
    (e z₀ z z' : E) (he : ‖e‖ = 1) (hker : D e = 0)
    {R A B k H C : ℝ} (hR : 1 ≤ R) (hmargin : B ≤ 2*A)
    (hk : 0 < k) (hH : 0 ≤ H)
    (htrans : ∀ v, ⟪e,v⟫_ℝ = 0 → k * ‖v‖ ≤ ‖D v‖)
    (hz : ‖f z - f z₀ - D (z-z₀)‖ ≤ H * R^(-2*A))
    (hz' : ‖f z' - f z₀ - D (z'-z₀)‖ ≤ H * R^(-2*A))
    (hclose : ‖f z - f z'‖ ≤ C * R^(-B)) :
    ‖radialMiddlePerp e (z-z')‖ ≤ ((C+2*H)/k)*R^(-B) := by
  have h := radialMiddleTaylor_projection f D e z₀ z z' he hker hk htrans hz hz' hclose
  have hr := mul_le_mul_of_nonneg_left (radialMiddleTaylor_power R A B hR hmargin) hH
  calc
    _ ≤ (C*R^(-B) + H*R^(-2*A) + H*R^(-2*A))/k := h
    _ ≤ ((C+2*H)*R^(-B))/k := by
      apply div_le_div_of_nonneg_right _ hk.le
      nlinarith only [hr]
    _ = _ := by ring

/-- Rescale both positions by the same factor. The resulting projected
distance is bounded by the single relative contact radius R^(A-B). -/
theorem radialMiddleTaylor_rescale (e z z' : E) {R A B K : ℝ}
    (hR : 0 < R) (h : ‖radialMiddlePerp e (z-z')‖ ≤ K*R^(-B)) :
    ‖radialMiddlePerp e (R^A • z) - radialMiddlePerp e (R^A • z')‖
      ≤ K * R^(A-B) := by
  rw [← radialMiddlePerp_sub, ← smul_sub, radialMiddlePerp_smul, norm_smul,
    Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hR.le _)]
  calc
    _ ≤ R^A * (K*R^(-B)) := mul_le_mul_of_nonneg_left h (Real.rpow_nonneg hR.le _)
    _ = K*R^(A-B) := by
      rw [sub_eq_add_neg A B, Real.rpow_add hR]
      ring

/-- Manuscript (5), with the full projected distance in the rescaled
coordinates. Only the common witness and the supplied geometric bounds
are used; no measurable selection of that witness is required. -/
theorem radialMiddleTaylor_contact (f : E → F) (D : E →L[ℝ] F)
    (e z₀ z z' : E) (he : ‖e‖ = 1) (hker : D e = 0)
    {R A B k H C : ℝ} (hR : 1 ≤ R) (hmargin : B ≤ 2*A)
    (hk : 0 < k) (hH : 0 ≤ H)
    (htrans : ∀ v, ⟪e,v⟫_ℝ = 0 → k * ‖v‖ ≤ ‖D v‖)
    (hz : ‖f z - f z₀ - D (z-z₀)‖ ≤ H * R^(-2*A))
    (hz' : ‖f z' - f z₀ - D (z'-z₀)‖ ≤ H * R^(-2*A))
    (hclose : ‖f z - f z'‖ ≤ C * R^(-B)) :
    ‖radialMiddlePerp e (R^A • z) - radialMiddlePerp e (R^A • z')‖
      ≤ ((C+2*H)/k)*R^(A-B) :=
  radialMiddleTaylor_rescale e z z' (by linarith)
    (radialMiddleTaylor_projection_scale f D e z₀ z z' he hker hR hmargin hk hH htrans hz hz' hclose)

/-- An ordinary quadratic Taylor estimate on a parent of diameter
D₀ R^(-A) supplies exactly the remainder used above. -/
theorem radialMiddleTaylor_parent_remainder (f : E → F) (D : E →L[ℝ] F)
    (z₀ z : E) {R A H D₀ : ℝ} (hR : 0 < R) (hH : 0 ≤ H)
    (hdiam : ‖z-z₀‖ ≤ D₀*R^(-A))
    (hTaylor : ‖f z - f z₀ - D (z-z₀)‖ ≤ H*‖z-z₀‖^2) :
    ‖f z - f z₀ - D (z-z₀)‖ ≤ (H*D₀^2)*R^(-2*A) := by
  have hp : ‖z-z₀‖^2 ≤ (D₀*R^(-A))^2 := by
    have h0 : 0 ≤ ‖z-z₀‖ := norm_nonneg _
    gcongr
  calc
    _ ≤ H*(D₀*R^(-A))^2 := hTaylor.trans (mul_le_mul_of_nonneg_left hp hH)
    _ = _ := by
      have heq : R^(-2*A) = R^(-A)*R^(-A) := by
        rw [show -2*A = -A + -A by ring, Real.rpow_add hR]
      rw [heq]
      ring

/-- Slack from the positive contact margin is exactly the factor
R^(-(2A-B)), before or after the common rescaling. -/
theorem radialMiddleTaylor_margin_ratio {R A B ε : ℝ} (hR : 1 ≤ R)
    (hmargin : ε ≤ 2*A-B) :
    R^(-2*A)/R^(-B) ≤ R^(-ε) := by
  have hr : 0 < R := by linarith
  have heq : R^(-2*A) = R^(B-2*A)*R^(-B) := by
    rw [← Real.rpow_add hr]
    congr 1
    ring
  rw [heq, mul_div_cancel_right₀ _ (Real.rpow_pos_of_pos hr _).ne']
  exact Real.rpow_le_rpow_of_exponent_le hR (by linarith)


/-- The whole contact set maps into one ball in the fixed witness
projection, not a union of balls associated to varying directions. -/
theorem radialMiddleTaylor_contact_subset (f : E → F) (D : E →L[ℝ] F)
    (Q : Set E) (e z₀ z : E) (he : ‖e‖ = 1) (hker : D e = 0)
    {R A B k H C : ℝ} (hR : 1 ≤ R) (hmargin : B ≤ 2*A)
    (hk : 0 < k) (hH : 0 ≤ H)
    (htrans : ∀ v, ⟪e,v⟫_ℝ = 0 → k * ‖v‖ ≤ ‖D v‖)
    (hz : ‖f z - f z₀ - D (z-z₀)‖ ≤ H * R^(-2*A))
    (hQ : ∀ y ∈ Q, ‖f y - f z₀ - D (y-z₀)‖ ≤ H * R^(-2*A)) :
    {y ∈ Q | ‖f y - f z‖ ≤ C * R^(-B)} ⊆
      (fun y : E => radialMiddlePerp e (R^A • y)) ⁻¹'
        Metric.closedBall (radialMiddlePerp e (R^A • z)) (((C+2*H)/k)*R^(A-B)) := by
  intro y hy
  change y ∈ Q ∧ ‖f y - f z‖ ≤ C * R^(-B) at hy
  change dist (radialMiddlePerp e (R^A • y)) (radialMiddlePerp e (R^A • z)) ≤ _
  rw [dist_eq_norm]
  exact radialMiddleTaylor_contact f D e z₀ y z he hker hR hmargin hk hH htrans
    (hQ y hy.1) hz hy.2


end Falconer
