import Falconer.ActualLiteralOuterFixedBudgets
open Set
namespace Falconer
noncomputable section
/-- The cutoff orders can be increased to dominate every inner
order requirement without reselecting any fixed numerical slack. -/
theorem actualLiteral_outer_orders_monotone (n:ℕ) (σ₀ target:ℝ) (hσ₀:0<σ₀) :
    ∃ j₀ JB₀:ℕ,∀ j≥j₀,∀ JB≥JB₀,∀ σ err:ℝ, σ₀≤σ→σ≤1→0≤err→err≤σ→
    let TA := target+3
    let TB := target+7
    let TAp := target+2
    let TBp := target+2
    TAp+σ≤TA ∧ TBp+4*err+σ≤TB ∧ target+2*σ≤TAp ∧ target+2*σ≤TBp ∧
    ((3*(n+2)+1:ℕ):ℝ)+TB≤(26*σ)*(JB:ℝ) ∧
    2*(n+3:ℕ)+2+4*err+σ+TA≤32*σ*(j+1:ℕ) := by
  obtain ⟨j₀,JB₀,H⟩ := actualLiteral_outer_orders n σ₀ target hσ₀
  refine ⟨j₀,JB₀,?_⟩
  intro j hj JB hJB σ err hσ hσ₁ he heσ
  dsimp only
  have hσp : 0≤σ := hσ₀.le.trans hσ
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩ := H σ err hσ hσ₁ he heσ
  exact ⟨h₁,h₂,h₃,h₄,
    h₅.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast hJB) (by positivity)),
    h₆.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast (show j₀+1≤j+1 by omega)) (by positivity))⟩

/-- The literal full-test family has Jtest=2N+4. Its extra linear
growth is paid by the same rounded slack, not a fixed J chosen
independently of N. -/
theorem actualLiteral_outer_varying_test_budget
    (σ₀ MB Bdiam ctest:ℝ) (hσ₀:0<σ₀) (hMB:0≤MB) (hBdiam:0≤Bdiam) (hctest:0≤ctest) :
    ∃ N₀:ℕ,∀ N≥N₀,∀ s:ℕ,0<N→σ₀≤(s:ℝ)/N→
    4*ctest*(MB*Bdiam)*(2*(N:ℝ)+4)≤((2:ℝ)^s)^450 := by
  obtain ⟨N₀,H⟩ := actualLiteral_dyadic_poly_absorb (C:=16*ctest*(MB*Bdiam)) (by positivity) hσ₀ 1
  refine ⟨N₀,?_⟩
  intro N hN s hNp hσ
  have hR : 1≤(2:ℝ)^N := one_le_pow₀ (by norm_num)
  have hZ : 1≤(2:ℝ)^s := one_le_pow₀ (by norm_num)
  have hh : ((2:ℝ)^N)^σ₀≤(2:ℝ)^s := by
    rw [←actualDyadicSlack_eq N s hNp]
    exact Real.rpow_le_rpow_of_exponent_le hR hσ
  calc
    _ ≤ 4*ctest*(MB*Bdiam)*(4*((N:ℝ)+1)) := mul_le_mul_of_nonneg_left
      (by linarith [Nat.cast_nonneg (α:=ℝ) N]) (by positivity)
    _ = 16*ctest*(MB*Bdiam)*((N:ℝ)+1)^1 := by ring
    _ ≤ ((2:ℝ)^N)^σ₀ := H N hN
    _ ≤ (2:ℝ)^s := hh
    _ ≤ _ := by simpa using pow_le_pow_right₀ hZ (show 1≤(450:ℕ) by decide)
end
end Falconer
