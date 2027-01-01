import Falconer.AnnularPhaseGradient
import Mathlib.Tactic

/-! Quantitative flat angular separation before local Hessian analysis.
The two poles are measured by Euclidean chord distance. -/
open scoped InnerProductSpace
namespace Falconer

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem flat_projection_norm_sq {θ q : E} (hθ : ‖θ‖ = 1) (hq : ‖q‖ = 1) :
    ‖θ - ⟪θ,q⟫_ℝ • q‖ ^ 2 = 1 - ⟪θ,q⟫_ℝ ^ 2 := by
  rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs,
    hθ, hq, mul_one, sq_abs]
  ring

theorem flat_projection_near_one_pole {θ q : E} (hθ : ‖θ‖ = 1) (hq : ‖q‖ = 1) :
    min ‖q - θ‖ ‖q + θ‖ ≤ 2 * ‖θ - ⟪θ,q⟫_ℝ • q‖ := by
  let c := ⟪θ,q⟫_ℝ
  have hinner : |c| ≤ 1 := by simpa only [c,hθ,hq,one_mul] using abs_real_inner_le_norm θ q
  obtain ⟨hl,hu⟩ := abs_le.mp hinner
  have hsq := flat_projection_norm_sq hθ hq
  change ‖θ - c • q‖ ^ 2 = 1 - c^2 at hsq
  have hnm : 0 ≤ ‖θ - c • q‖ := norm_nonneg _
  by_cases hc : 0 ≤ c
  · refine (min_le_left _ _).trans ?_
    have hh : ‖q - θ‖ ^ 2 = 2 * (1-c) := by
      rw [norm_sub_sq_real, hq, hθ, real_inner_comm θ q]
      dsimp [c]
      ring
    have ht : 0 ≤ c * (1-c) := mul_nonneg hc (by linarith)
    change ‖q-θ‖ ≤ 2 * ‖θ - c • q‖
    by_contra! hgt
    have ht' := mul_pos (sub_pos.mpr hgt)
      (show 0 < ‖q-θ‖ + 2 * ‖θ - c • q‖ from by linarith)
    nlinarith [sq_nonneg ‖θ - c • q‖]
  · refine (min_le_right _ _).trans ?_
    have hh : ‖q + θ‖ ^ 2 = 2 * (1+c) := by
      rw [norm_add_sq_real, hq, hθ, real_inner_comm θ q]
      dsimp [c]
      ring
    have ht : 0 ≤ (-c) * (1+c) := mul_nonneg (by linarith) (by linarith)
    change ‖q+θ‖ ≤ 2 * ‖θ - c • q‖
    by_contra! hgt
    have ht' := mul_pos (sub_pos.mpr hgt)
      (show 0 < ‖q+θ‖ + 2 * ‖θ - c • q‖ from by linarith)
    nlinarith [sq_nonneg ‖θ - c • q‖]

/-- A small perturbed angular gradient must occur in one of two explicit
caps, up to the uniform error from the flat gradient. -/
theorem angular_two_flat_caps_of_gradient_error {θ q g : E} (hθ : ‖θ‖ = 1) (hq : ‖q‖ = 1)
    {η τ : ℝ} (he : ‖g - (θ - ⟪θ,q⟫_ℝ • q)‖ ≤ η) (hg : ‖g‖ ≤ τ) :
    ‖q - θ‖ ≤ 2*(τ+η) ∨ ‖q + θ‖ ≤ 2*(τ+η) := by
  have hh : ‖θ - ⟪θ,q⟫_ℝ • q‖ ≤ τ + η := by
    calc
      _ ≤ ‖g‖ + ‖g - (θ - ⟪θ,q⟫_ℝ • q)‖ := by
        have h := norm_sub_le g (g - (θ - ⟪θ,q⟫_ℝ • q))
        rwa [sub_sub_cancel] at h
      _ ≤ _ := add_le_add hg he
  exact min_le_iff.mp ((flat_projection_near_one_pole hθ hq).trans (by linarith))

end Falconer
