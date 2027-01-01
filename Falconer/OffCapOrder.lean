import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Lean.Elab.Tactic.Omega

/-! The normalized discarded angular integral pays the cost of returning
the Gaussian prefactor, using a fixed number of extra scalar integrations. -/

namespace Falconer

def offCapIntegrationOrder (n J : ℕ) : ℕ := J + (n + 1) / 2 + 1

theorem offCap_order_arithmetic (n J : ℕ) :
    n + 2 * J + 2 ≤ 2 * offCapIntegrationOrder n J ∧
    offCapIntegrationOrder n J ≤ 2 * J + n + 3 := by
  unfold offCapIntegrationOrder
  omega

theorem normalized_offCap_decay
    (n J : ℕ) {freq A : ℝ} (hf : 1 ≤ freq) (hA : 1 ≤ A) :
    freq ^ ((n : ℝ) / 2) *
      (freq ^ (-(offCapIntegrationOrder n J : ℝ)) * A ^ offCapIntegrationOrder n J) ≤
      freq ^ (-(J : ℝ)) * A ^ (2 * J + n + 3) := by
  have hf0 : 0 < freq := zero_lt_one.trans_le hf
  have hA0 : 0 ≤ A := zero_le_one.trans hA
  have hc : (n : ℝ) + 2 * (J : ℝ) + 2 ≤ 2 * (offCapIntegrationOrder n J : ℝ) := by
    exact_mod_cast (offCap_order_arithmetic n J).1
  have he : (n : ℝ) / 2 + -(offCapIntegrationOrder n J : ℝ) ≤ -(J : ℝ) := by
    linarith
  rw [← mul_assoc, ← Real.rpow_add hf0]
  exact mul_le_mul (Real.rpow_le_rpow_of_exponent_le hf he)
    (pow_le_pow_right₀ hA (offCap_order_arithmetic n J).2)
    (pow_nonneg hA0 _) (Real.rpow_nonneg hf0.le _)

end Falconer
