import Mathlib

namespace Falconer
noncomputable section

/-- Monotonicity of the explicit local transverse projection and
rounding costs under the original rich fraction lower bound. -/
theorem ren_local_product_costs
    {a a₀ Cq Cβ H q β : ℝ} {k : ℕ}
    (ha₀ : 0<a₀) (ha : a₀≤a) (hCq : 0≤Cq) (hCβ : 0≤Cβ) (hH : 0≤H) :
    (16*Cq/a^2)*2^q≤(16*Cq/a₀^2)*2^q ∧
      max 1 (((4*Cβ*(2/a)^(k+2))*H^β)^(1/((k+2:ℕ):ℝ)))≤
        max 1 (((4*Cβ*(2/a₀)^(k+2))*H^β)^(1/((k+2:ℕ):ℝ))) := by
  have ha' : 0<a := ha₀.trans_le ha
  have hp : 0<a₀^2 := by positivity
  have hpow : a₀^2≤a^2 := pow_le_pow_left₀ ha₀.le ha 2
  have hdiv : 2/a≤2/a₀ := div_le_div_of_nonneg_left (by norm_num) ha₀ ha
  have hdiv0 : 0≤2/a := by positivity
  refine ⟨mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left (by positivity) hp hpow) (by positivity),?_⟩
  apply max_le_max le_rfl
  apply Real.rpow_le_rpow (by positivity) _ (by positivity)
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ hdiv0 hdiv _) (by positivity)) (by positivity)

/-- The actual rounded transverse cardinal lower is stable after
replacing its projection cost by any upper cost. -/
theorem ren_local_product_card_normalized
    {K K' A r J X : ℝ} (hK' : 0<K') (hA : 0<A) (hr : 0<r) (hJ : 0<J) (hX : 0≤X)
    (hK : K≤K') (h : 1≤K*A*r*J*X) :
    1/(K'*A*J)≤X*r := by
  apply (div_le_iff₀ (by positivity : 0<K'*A*J)).mpr
  calc
    _ ≤ _ := h
    _ = K*(A*r*J*X) := by ring
    _ ≤ K'*(A*r*J*X) := mul_le_mul_of_nonneg_right hK (by positivity)
    _ = _ := by ring

end
end Falconer
