import Falconer.MetricAngularFootprint

/-! Spatial inverse-time differential without differentiating the inverse
chart twice. Quantities from the fixed-direction Gauss variation enter the
ordinary chain rule along a line with moving signed endpoint time. -/
open scoped InnerProductSpace
namespace Falconer

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem hasDerivAt_ray_at_moving_time {q : ℝ × ℝ → E} {τ : ℝ → ℝ} {s : ℝ}
    {v : ℝ} (hτ : HasDerivAt τ v s) (hq : DifferentiableAt ℝ q (s,τ s)) :
    HasDerivAt (fun r ↦ q (r,τ r))
      (rayVariation q s (τ s) + v • rayVelocity q s (τ s)) s := by
  have hf := hq.hasFDerivAt.comp_hasDerivAt s ((hasDerivAt_id s).prodMk hτ)
  have hsplit : ((1:ℝ),v) = (1,0) + v • (0,1) := by simp [Prod.smul_mk]
  simpa only [Function.comp_def,hsplit,map_add,map_smul,rayVariation,rayVelocity] using hf

theorem metricInverseTime_derivative_of_variation
    (G : E → E →L[ℝ] E) {q : ℝ × ℝ → E} {τ : ℝ → ℝ} {s : ℝ}
    {v : ℝ} {z : E} (hτ : HasDerivAt τ v s)
    (hq : DifferentiableAt ℝ q (s,τ s))
    (hz : HasDerivAt (fun r ↦ q (r,τ r)) z s)
    (horth : rayGaussPair G q s (τ s) = 0) (hunit : raySpeedSq G q s (τ s) = 1) :
    v = ⟪G (q (s,τ s)) (rayVelocity q s (τ s)),z⟫_ℝ := by
  rw [← hz.deriv, (hasDerivAt_ray_at_moving_time hτ hq).deriv,
    inner_add_right, real_inner_smul_right]
  change v = rayGaussPair G q s (τ s) + v * raySpeedSq G q s (τ s)
  rw [horth,hunit,mul_one,zero_add]

end Falconer
