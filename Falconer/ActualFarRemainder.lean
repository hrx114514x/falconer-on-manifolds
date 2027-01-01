import Falconer.ActualFarCellEnergySum

open Set MeasureTheory Metric
open scoped BigOperators Interval
namespace Falconer
noncomputable section

/-- Direct stationary error in absolute physical units. The persistent
angular jet budget occurs only in the fixed dimension overhead; the
chosen remainder order uses the scale contraction. -/
theorem far_stationary_remainder_contraction (n j : ℕ) {lam W q B : ℝ}
    (hlam : 1≤lam) (hW : 1≤W) (hq : 0≤q) (hB : 0≤B)
    (hcontract : W^2/lam≤q) :
    B*(lam^(-(n:ℝ)/2-(j+1:ℕ))*W^(2*(j+1)+n+3)) ≤
      B*W^(n+3)*q^(j+1) := by
  have hlam' : 0<lam := zero_lt_one.trans_le hlam
  have hpow : lam^(-(n:ℝ)/2) ≤ 1 := by
    exact Real.rpow_le_one_of_one_le_of_nonpos hlam (by linarith [Nat.cast_nonneg (α := ℝ) n])
  have he : lam^(-(n:ℝ)/2-(j+1:ℕ))*W^(2*(j+1)+n+3) =
      lam^(-(n:ℝ)/2)*W^(n+3)*(W^2/lam)^(j+1) := by
    rw [show -(n:ℝ)/2-(j+1:ℕ) = -(n:ℝ)/2 + -((j+1:ℕ):ℝ) by push_cast; ring,
      Real.rpow_add hlam',Real.rpow_neg hlam'.le,Real.rpow_natCast,
      show W^(2*(j+1)+n+3)=(W^2)^(j+1)*W^(n+3) by
        rw [← pow_mul,← pow_add]; congr 1 <;> omega,div_pow,div_eq_mul_inv]
    ring
  rw [he]
  have hq' : 0≤W^2/lam := by positivity
  have hp := pow_le_pow_left₀ hq' hcontract (j+1)
  calc
    _ ≤ B*(1*W^(n+3)*q^(j+1)) := by gcongr
    _ = _ := by ring

theorem far_pair_stationary_difference {I₁ I₂ P₁ P₂ : ℂ}
    {M₁ M₂ E₁ E₂ : ℝ} (hM₁ : 0≤M₁) (hE₁ : 0≤E₁)
    (hI₁ : ‖I₁‖≤M₁) (hI₂ : ‖I₂‖≤M₂)
    (h₁ : ‖I₁-P₁‖≤E₁) (h₂ : ‖I₂-P₂‖≤E₂) :
    ‖I₁*I₂-P₁*P₂‖ ≤ E₁*M₂+(M₁+E₁)*E₂ := by
  have hP₁ : ‖P₁‖≤M₁+E₁ := by
    have he : P₁ = I₁-(I₁-P₁) := by ring
    rw [he]
    exact (norm_sub_le _ _).trans (add_le_add hI₁ h₁)
  rw [show I₁*I₂-P₁*P₂ = (I₁-P₁)*I₂+P₁*(I₂-P₂) by ring]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,norm_mul]
  exact add_le_add (mul_le_mul h₁ hI₂ (norm_nonneg _) hE₁)
    (mul_le_mul hP₁ h₂ (norm_nonneg _) (add_nonneg hM₁ hE₁))

/-- The finite physical shell cutoff has size at most one. Thus a common
pointwise genuine two-angle approximation bound gives the integrated
absolute remainder, with no derivative of the remainder required. -/
theorem far_radial_pair_remainder
    (I₁ I₂ P₁ P₂ : ℝ → ℂ) {M₁ M₂ E₁ E₂ : ℝ}
    (hM₁ : 0≤M₁) (hE₁ : 0≤E₁)
    (hI₁ : ∀ t∈Icc (1/4:ℝ) 4, ‖I₁ t‖≤M₁)
    (hI₂ : ∀ t∈Icc (1/4:ℝ) 4, ‖I₂ t‖≤M₂)
    (h₁ : ∀ t∈Icc (1/4:ℝ) 4, ‖I₁ t-P₁ t‖≤E₁)
    (h₂ : ∀ t∈Icc (1/4:ℝ) 4, ‖I₂ t-P₂ t‖≤E₂) :
    ‖∫ t in (1/4:ℝ)..4, (graphShellBump t:ℂ)*(I₁ t*I₂ t-P₁ t*P₂ t)‖ ≤
      (15/4)*(E₁*M₂+(M₁+E₁)*E₂) := by
  refine intervalIntegral.norm_integral_le_of_norm_le_const
    (C := E₁*M₂+(M₁+E₁)*E₂) ?_ |>.trans_eq ?_
  · intro t ht
    have ht' : t∈Icc (1/4:ℝ) 4 := by
      rw [uIoc_of_le (by norm_num : (1/4:ℝ)≤4)] at ht
      exact ⟨ht.1.le,ht.2⟩
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (graphShellBump_properties.2.1 t).1]
    refine (mul_le_mul_of_nonneg_right (graphShellBump_properties.2.1 t).2 (norm_nonneg _)).trans ?_
    rw [one_mul]
    exact far_pair_stationary_difference hM₁ hE₁ (hI₁ t ht') (hI₂ t ht') (h₁ t ht') (h₂ t ht')
  · rw [show (4:ℝ)-(1/4)=15/4 by norm_num,abs_of_pos (by norm_num : (0:ℝ)<15/4)]
    ring
end
end Falconer
