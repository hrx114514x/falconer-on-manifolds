import Falconer.ActualBScaleBudget
import Falconer.ActualShellResidualAlgebra
open Set
namespace Falconer
noncomputable section

/-- The manuscript's actual mask scale also contracts the inverse
stationary expansion. X=2^(v-a), L=2^longest and Z=R^σ. -/
theorem inverse_symbol_budget_contraction {Z X L : ℝ}
    (hZ : 1≤Z) (hX : Z^20≤X) (hL : 0≤L) (hLX : L^2≤X*Z^2) :
    (rejectionSymbolBudget Z L)^2/X ≤ 1/Z^18 := by
  have hZp : 0<Z := by linarith
  have hXp : 0<X := (by positivity : 0<Z^20).trans_le hX
  unfold rejectionSymbolBudget
  by_cases H : L/Z^50≤1
  · rw [max_eq_left H,mul_one]
    apply (div_le_div_iff₀ hXp (by positivity : 0<Z^18)).mpr
    simpa only [one_mul,←pow_add] using hX
  · rw [max_eq_right (le_of_not_ge H)]
    apply (div_le_iff₀ hXp).mpr
    calc
      _ = L^2/Z^98 := by field_simp; ring
      _ ≤ (X*Z^2)/Z^98 := div_le_div_of_nonneg_right hLX (by positivity)
      _ = X/Z^96 := by field_simp; ring
      _ = X*(Z^96)⁻¹ := div_eq_mul_inv _ _
      _ ≤ X*(Z^18)⁻¹ := mul_le_mul_of_nonneg_left
        (inv_anti₀ (by positivity) (pow_le_pow_right₀ hZ (by norm_num))) hXp.le
      _ = (1/Z^18)*X := by rw [one_div,mul_comm]

/-- Fixed dimension/chart constants and the factor two at the lower
shell edge are absorbed by two powers of Z. The residual contraction
then applies on all actual separated pairs simultaneously. -/
theorem inverse_symbol_actual_shell_contraction {Z X L W C d₀ : ℝ}
    (hZ : 1≤Z) (hX : Z^20≤X) (hL : 0≤L) (hLX : L^2≤X*Z^2)
    (hW : 0≤W) (hC : 0≤C) (hWb : W≤C*rejectionSymbolBudget Z L)
    (hd₀ : 0<d₀) (hPay : 2*C^2≤d₀*Z^2) :
    W^2/(X/2)≤d₀*(1/Z^16) ∧ 0≤1/Z^16 ∧ 1/Z^16≤1 := by
  have hZp : 0<Z := by linarith
  have hXp : 0<X := (by positivity : 0<Z^20).trans_le hX
  have hW₀ := inverse_symbol_budget_contraction hZ hX hL hLX
  refine ⟨?_,by positivity,?_⟩
  · calc
      _ = 2*W^2/X := by ring
      _ ≤ 2*(C*rejectionSymbolBudget Z L)^2/X :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hW hWb _) (by norm_num)) hXp.le
      _ = (2*C^2)*((rejectionSymbolBudget Z L)^2/X) := by ring
      _ ≤ (2*C^2)*(1/Z^18) := mul_le_mul_of_nonneg_left hW₀ (by positivity)
      _ ≤ (d₀*Z^2)*(1/Z^18) := mul_le_mul_of_nonneg_right hPay (by positivity)
      _ = d₀*(1/Z^16) := by field_simp; ring
  · exact (div_le_one (by positivity : 0<Z^16)).mpr (one_le_pow₀ hZ)

end
end Falconer
