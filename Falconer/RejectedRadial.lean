import Falconer.Nonstationary
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

open Set MeasureTheory
open scoped Interval

namespace Falconer

/-- The combined scalar test is stable under a perturbation of the sum.
No signed lower bound or separate scalar test at each endpoint is needed. -/
theorem abs_scalar_of_failed_test {S S₀ τ : ℝ}
    (hfail : τ < |S₀|) (hpert : |S - S₀| ≤ τ / 2) :
    τ / 2 < |S| := by
  have ht := abs_add_le (S₀ - S) S
  rw [sub_add_cancel, abs_sub_comm S₀ S] at ht
  linarith

/-- Moving the two spatial points to their centers at a fixed angle
costs the sum of the two position-to-center phase discrepancies. -/
theorem scalar_spatial_difference_perturbation {x y c d L M : ℝ}
    (hx : |x - c| ≤ L) (hy : |y - d| ≤ M) :
    |(x - y) - (c - d)| ≤ L + M := by
  rw [show x - y - (c - d) = (x - c) + (d - y) by ring]
  exact (abs_add_le _ _).trans (add_le_add hx (by simpa only [abs_sub_comm y d] using hy))

/-- Sum the spatial transfers at the actual angles and the angular
transfers of the center differences at both endpoints. -/
theorem scalar_pair_perturbation {S₁ S₂ T₁ T₂ U₁ U₂ a₁ a₂ b₁ b₂ : ℝ}
    (h₁ : |S₁ - T₁| ≤ a₁) (h₂ : |S₂ - T₂| ≤ a₂)
    (h₃ : |T₁ - U₁| ≤ b₁) (h₄ : |T₂ - U₂| ≤ b₂) :
    |(S₁ + S₂) - (U₁ + U₂)| ≤ a₁ + a₂ + b₁ + b₂ := by
  rw [show S₁ + S₂ - (U₁ + U₂) =
    ((S₁ - T₁) + (S₂ - T₂)) + ((T₁ - U₁) + (T₂ - U₂)) by ring]
  have h12 := (abs_add_le (S₁ - T₁) (S₂ - T₂)).trans (add_le_add h₁ h₂)
  have h34 := (abs_add_le (T₁ - U₁) (T₂ - U₂)).trans (add_le_add h₃ h₄)
  have h := (abs_add_le ((S₁ - T₁) + (S₂ - T₂))
      ((T₁ - U₁) + (T₂ - U₂))).trans (add_le_add h12 h34)
  linarith

/-- Radial rejection at fixed spatial points and angles. Only the radial
cutoff is differentiated. The complex phase may have either sign. -/
theorem rejected_radial_slice_decay {a b R S S₀ τ : ℝ}
    (hab : a ≤ b) (hR : 0 < R) (hτ : 0 < τ)
    (hfail : τ < |S₀|) (hpert : |S - S₀| ≤ τ / 2)
    (g : ℕ → ℝ → ℂ) (hc : ∀ n, ContinuousOn (g n) [[a, b]])
    (hd : ∀ n, ∀ x ∈ Ioo (min a b) (max a b), HasDerivAt (g n) (g (n + 1) x) x)
    (hz : ∀ n, g n a = 0 ∧ g n b = 0) (n : ℕ) :
    ‖∫ x in a..b, Complex.exp ((((R * S : ℝ) : ℂ) * Complex.I) * (x : ℂ)) * g 0 x‖ ≤
      (∫ x in a..b, ‖g n x‖) / (R * (τ / 2)) ^ n := by
  have hS := abs_scalar_of_failed_test hfail hpert
  have hhalf : 0 < τ / 2 := by positivity
  have hS_ne : S ≠ 0 := abs_pos.mp (hhalf.trans hS)
  refine (radial_integral_decay hab (mul_ne_zero hR.ne' hS_ne) g hc hd hz n).trans ?_
  apply div_le_div_of_nonneg_left
  · exact intervalIntegral.integral_nonneg hab fun _ _ => norm_nonneg _
  · exact pow_pos (mul_pos hR hhalf) _
  · apply pow_le_pow_left₀ (mul_nonneg hR.le hhalf.le)
    rw [abs_mul, abs_of_pos hR]
    exact mul_le_mul_of_nonneg_left hS.le hR.le

end Falconer
