import Falconer.ActualFarCollisionAssembly
import Falconer.ActualNearCoefficientBound

open Set MeasureTheory
open scoped ENNReal Interval BigOperators
namespace Falconer
noncomputable section

/-- The growth of an order-k genuine coefficient is absorbed by its
own inverse physical stationary frequency before the radial average. -/
theorem far_stationary_coefficient_absorb (n k : ℕ) {x S B : ℝ} {c : ℂ}
    (hx : 0 < x) (hS : 1 ≤ S) (hB : 0 ≤ B) (hfreq : S^2 ≤ x)
    (hc : ‖c‖ ≤ B*S^(k+k)) :
    ‖((x ^ (-((n:ℝ)/2+k)) : ℝ):ℂ) * c‖ ≤ B*x^(-(n:ℝ)/2) := by
  have hk : S^(k+k) ≤ x^k := by
    rw [show k+k=2*k by omega,pow_mul]
    exact pow_le_pow_left₀ (by positivity) hfreq _
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.rpow_nonneg hx.le _)]
  have he : x ^ (-((n:ℝ)/2+k)) * x^k = x^(-(n:ℝ)/2) := by
    rw [← Real.rpow_natCast,← Real.rpow_add hx]
    congr 1
    ring
  calc
    _ ≤ x ^ (-((n:ℝ)/2+k)) * (B*x^k) :=
      mul_le_mul_of_nonneg_left (hc.trans (mul_le_mul_of_nonneg_left hk hB)) (Real.rpow_nonneg hx.le _)
    _ = _ := by rw [← he]; ring

noncomputable def farStationaryTerm (n k : ℕ) (V D sign t : ℝ) (c : ℂ) : ℂ :=
  Complex.exp ((((V*sign*D:ℝ):ℂ)*Complex.I)*(t:ℂ)) *
    (((V*t*D) ^ (-((n:ℝ)/2+k)) : ℝ):ℂ) * c

/-- For two exact physical stationary terms with independent signs and
their own coefficient orders, the radial integral is a bounded
multiple of the true *distance difference* collision kernel. -/
theorem far_stationary_coefficient_pair (n k l : ℕ) :
    ∃ C ≥ (0:ℝ), ∀ {V P c D₁ D₂ S B₁ B₂ sign₁ sign₂ : ℝ} {a₁ a₂ : ℂ},
      0 < V → 0 < P → 0 < c → c/P ≤ D₁ → c/P ≤ D₂ →
      1 ≤ S → S^2 ≤ V*D₁ → S^2 ≤ V*D₂ → 0 ≤ B₁ → 0 ≤ B₂ →
      ‖a₁‖ ≤ B₁*S^(k+k) → ‖a₂‖ ≤ B₂*S^(l+l) →
      (sign₁ = 1 ∨ sign₁ = -1) → (sign₂ = 1 ∨ sign₂ = -1) →
      ‖∫ t in (1/4:ℝ)..4, (graphShellBump t : ℂ) *
        farStationaryTerm n k V D₁ sign₁ t a₁ * farStationaryTerm n l V D₂ sign₂ t a₂‖ ≤
        C*(B₁*B₂)*(c^(-(n:ℝ))*(V/P)^(-(n:ℝ))) *
          TranslatedBinCollision.collisionKernel V⁻¹ (D₁,D₂) := by
  obtain ⟨C,hC,HC⟩ := far_radial_difference_kernel ((n:ℝ)+k+l)
  refine ⟨C,hC,?_⟩
  intro V P c D₁ D₂ S B₁ B₂ sign₁ sign₂ a₁ a₂ hV hP hc hD₁ hD₂ hS hf₁ hf₂ hB₁ hB₂ ha₁ ha₂ hs₁ hs₂
  have hd₁ : 0 < D₁ := (div_pos hc hP).trans_le hD₁
  have hd₂ : 0 < D₂ := (div_pos hc hP).trans_le hD₂
  let z₁ := (((V*D₁) ^ (-((n:ℝ)/2+k)) : ℝ):ℂ) * a₁
  let z₂ := (((V*D₂) ^ (-((n:ℝ)/2+l)) : ℝ):ℂ) * a₂
  let f := fun t : ℝ => Complex.exp ((((V*(sign₁*D₁+sign₂*D₂):ℝ):ℂ)*Complex.I)*(t:ℂ)) *
    farRadialAmplitude ((n:ℝ)+k+l) t
  have H₁ := far_stationary_coefficient_absorb n k (mul_pos hV hd₁) hS hB₁ hf₁ ha₁
  have H₂ := far_stationary_coefficient_absorb n l (mul_pos hV hd₂) hS hB₂ hf₂ ha₂
  have H := HC hV hd₁.le hd₂.le hs₁ hs₂
  have he : (∫ t in (1/4:ℝ)..4, (graphShellBump t : ℂ) *
        farStationaryTerm n k V D₁ sign₁ t a₁ * farStationaryTerm n l V D₂ sign₂ t a₂) =
        ∫ t in (1/4:ℝ)..4, (z₁*z₂)*f t := by
    apply intervalIntegral.integral_congr
    intro t ht
    have ht' : 0 < t := by rw [uIcc_of_le (by norm_num : (1/4:ℝ)≤4)] at ht; linarith [ht.1]
    have hx₁ : (V*t*D₁) ^ (-((n:ℝ)/2+k)) =
        (V*D₁)^(-((n:ℝ)/2+k))*t^(-((n:ℝ)/2+k)) := by
      rw [show V*t*D₁=V*D₁*t by ring,Real.mul_rpow (by positivity) ht'.le]
    have hx₂ : (V*t*D₂) ^ (-((n:ℝ)/2+l)) =
        (V*D₂)^(-((n:ℝ)/2+l))*t^(-((n:ℝ)/2+l)) := by
      rw [show V*t*D₂=V*D₂*t by ring,Real.mul_rpow (by positivity) ht'.le]
    have hpow : t^(-((n:ℝ)/2+k))*t^(-((n:ℝ)/2+l)) = t^(-((n:ℝ)+k+l)) := by
      rw [← Real.rpow_add ht']
      congr 1
      ring
    have he₁ : Complex.exp ((((V*sign₁*D₁:ℝ):ℂ)*Complex.I)*(t:ℂ)) *
        Complex.exp ((((V*sign₂*D₂:ℝ):ℂ)*Complex.I)*(t:ℂ)) =
        Complex.exp ((((V*(sign₁*D₁+sign₂*D₂):ℝ):ℂ)*Complex.I)*(t:ℂ)) := by
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    simp only [farStationaryTerm,farRadialAmplitude,z₁,z₂,f,hx₁,hx₂]
    rw [← he₁,← hpow]
    push_cast
    ring
  rw [he,intervalIntegral.integral_const_mul,norm_mul,norm_mul]
  have hpref := far_stationary_prefactor_bound hV hP hc hD₁ hD₂ n
  calc
    _ ≤ (B₁*(V*D₁)^(-(n:ℝ)/2)*(B₂*(V*D₂)^(-(n:ℝ)/2))) *
        (C*TranslatedBinCollision.collisionKernel V⁻¹ (D₁,D₂)) := by
      gcongr
    _ = C*(B₁*B₂)*((V*D₁)^(-(n:ℝ)/2)*(V*D₂)^(-(n:ℝ)/2)) *
        TranslatedBinCollision.collisionKernel V⁻¹ (D₁,D₂) := by ring
    _ ≤ _ := by
      gcongr
      unfold TranslatedBinCollision.collisionKernel
      positivity
end
end Falconer
