import Falconer.ActualLiteralFarNumeric

open Set
namespace Falconer
noncomputable section

/-- Once σ is fixed, a single stationary order gives arbitrary
independent large-N power decay. All dimensions and constant
prefactors are fixed before N. -/
theorem actualFar_uniform_remainder_order (n M : ℕ) {σ : ℝ} (hσ : 0<σ) :
    ∃ J:ℕ, ∀ (N s : ℕ), σ*(N:ℝ)≤s →
      ∀ S q : ℝ, 0≤S → S≤(2:ℝ)^N → 0≤q → q≤(2:ℝ)^(-(s:ℝ)) →
      S^(n+3)*q^(J+1)≤(2:ℝ)^(-((M:ℝ)*N)) := by
  obtain ⟨J,hJ⟩ := exists_nat_gt (((n+3+M:ℕ):ℝ)/σ)
  refine ⟨J,?_⟩
  have hJ' : ((n+3+M:ℕ):ℝ)≤σ*(J+1:ℕ) := by
    have H := (div_lt_iff₀ hσ).mp hJ
    push_cast at H ⊢
    nlinarith
  intro N s hs S q hS hS' hq hq'
  have hJ'' : ((n+3+M:ℕ):ℝ)*N≤(s:ℝ)*(J+1:ℕ) :=
    (mul_le_mul_of_nonneg_right hJ' (Nat.cast_nonneg _)).trans
      (by push_cast; nlinarith [mul_le_mul_of_nonneg_right hs (show 0≤(J:ℝ)+1 by positivity)])
  calc
    _ ≤ ((2:ℝ)^N)^(n+3)*((2:ℝ)^(-(s:ℝ)))^(J+1) :=
      mul_le_mul (pow_le_pow_left₀ hS hS' _) (pow_le_pow_left₀ hq hq' _) (by positivity) (by positivity)
    _ = (2:ℝ)^((N:ℝ)*(n+3:ℕ)-(s:ℝ)*(J+1:ℕ)) := by
      rw [←Real.rpow_natCast,←Real.rpow_natCast,←Real.rpow_mul (by norm_num : (0:ℝ)≤2)]
      rw [←Real.rpow_natCast,←Real.rpow_mul (by norm_num : (0:ℝ)≤2)]
      rw [←Real.rpow_add (by norm_num : (0:ℝ)<2)]
      congr 1; ring
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by push_cast at hJ'' ⊢; nlinarith)

/-- Actual physical larger-pair radial decay is bounded by the same
exp-small power once the genuine distance frequency is ≥2^(19s).
The negative stationary dimensional prefactor only helps. -/
theorem actualFar_unbalanced_decay (n J s : ℕ) (hs : 1≤s) {L : ℝ}
    (hL : (2:ℝ)^(19*s)≤L) :
    L^(-(n:ℝ)/2)*(1+L/2)^(-(J:ℤ))≤(2:ℝ)^(-((s:ℝ)*J)) := by
  have hL1 : 1≤L := (one_le_pow₀ (by norm_num : (1:ℝ)≤2)).trans hL
  have hlarge : (2:ℝ)^s≤1+L/2 := by
    have H : (2:ℝ)^(s+1)≤(2:ℝ)^(19*s) := pow_le_pow_right₀ (by norm_num) (by omega)
    rw [pow_succ] at H
    linarith [H.trans hL]
  have hdim : L^(-(n:ℝ)/2)≤1 := Real.rpow_le_one_of_one_le_of_nonpos hL1 (by linarith [Nat.cast_nonneg (α:=ℝ) n])
  rw [zpow_neg,zpow_natCast]
  have hinv : ((1+L/2)^J)⁻¹≤(((2:ℝ)^s)^J)⁻¹ :=
    (inv_le_inv₀ (by positivity) (by positivity)).2 (pow_le_pow_left₀ (by positivity) hlarge _)
  calc
    _ ≤ 1*(((2:ℝ)^s)^J)⁻¹ := mul_le_mul hdim hinv (by positivity) zero_le_one
    _ = _ := by rw [one_mul,←pow_mul,←Real.rpow_natCast,←Real.rpow_neg (by norm_num : (0:ℝ)≤2)]; push_cast; ring_nf

end
end Falconer
