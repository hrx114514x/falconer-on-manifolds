import Falconer.RenNearActual

/-! Independently chosen epsilon-loss for the finite near-axis grid:
only the subdivision ratio changes, not the dimension-dependent
projected incidence bound. -/
namespace Falconer
noncomputable section
open scoped ENNReal BigOperators
open Classical
set_option maxHeartbeats 1000000

theorem renNear_choose_ratio (n l : ℕ) {η : ℝ} (hη : 0<η) :
    ∃ R : ℕ, 2≤R ∧ renGridStepFactor n (13^(n+1+l)) ≤ (R:ℝ≥0∞)^η := by
  let K : ℕ := 13^(n+1+l)
  let p : ℝ := 1/((n:ℝ)+1)
  have hK : (1:ℝ≥0∞) ≤ K := by
    dsimp [K]
    exact_mod_cast (one_le_pow₀ (by norm_num : (1:ℕ) ≤ 13) (n:=n+1+l))
  obtain ⟨M,hM⟩ := exists_nat_ge ((1+p)/η)
  have hMη : 1+p ≤ (M:ℝ)*η := (div_le_iff₀ hη).mp hM
  let R : ℕ := max 2 (K^M)
  refine ⟨R,le_max_left _ _,?_⟩
  calc
    _ = (K:ℝ≥0∞)^(1+p) := rfl
    _ ≤ (K:ℝ≥0∞)^((M:ℝ)*η) := ENNReal.rpow_le_rpow_of_exponent_le hK hMη
    _ = ((K^M:ℕ):ℝ≥0∞)^η := by push_cast; rw [← ENNReal.rpow_natCast,ENNReal.rpow_mul]
    _ ≤ (R:ℝ≥0∞)^η := ENNReal.rpow_le_rpow (by exact_mod_cast le_max_right 2 (K^M)) hη.le

theorem renNear_ratio_loss (n l R h : ℕ) {η : ℝ}
    (hR : renGridStepFactor n (13^(n+1+l)) ≤ (R:ℝ≥0∞)^η) :
    (renGridStepFactor n (13^(n+1+l)))^h ≤ ((R:ℝ≥0∞)^h)^η := by
  calc
    _ ≤ ((R:ℝ≥0∞)^η)^h := pow_le_pow_left' hR h
    _ = _ := by rw [← ENNReal.rpow_natCast,← ENNReal.rpow_mul,mul_comm η,ENNReal.rpow_mul,ENNReal.rpow_natCast]

end
end Falconer
