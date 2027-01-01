import Falconer.ActualFarCoefficientKernel

open Set MeasureTheory
open scoped ENNReal Interval BigOperators
namespace Falconer
noncomputable section

/-- In the noncomparable far case the unexpanded smaller true phase
is held fixed. The large stationary cap retains its own order-k
coefficient cancellation while the radial gap gives any fixed
negative power (including at either stationary sign). -/
theorem far_stationary_unbalanced_coefficient (n k J : ℕ) :
    ∃ C ≥ (0:ℝ), ∀ {V D d p S B sign : ℝ} {a : ℂ},
      0 < V → 0 < D → 2*d ≤ D → |p| ≤ d →
      1 ≤ S → S^2 ≤ V*D → 0 ≤ B → ‖a‖ ≤ B*S^(k+k) →
      (sign = 1 ∨ sign = -1) →
      ‖∫ t in (1/4:ℝ)..4, (graphShellBump t : ℂ) *
        farStationaryTerm n k V D sign t a *
        Complex.exp ((((V*p:ℝ):ℂ)*Complex.I)*(t:ℂ))‖ ≤
        C*B*(V*D)^(-(n:ℝ)/2)*(1+V*D/2)^(-(J:ℤ)) := by
  obtain ⟨C,hC,HC⟩ := farRadialKernel_order ((n:ℝ)/2+k) J
  refine ⟨C,hC,?_⟩
  intro V D d p S B sign a hV hD hd hp hS hf hB ha hs
  let z := (((V*D) ^ (-((n:ℝ)/2+k)) : ℝ):ℂ) * a
  let f := fun t : ℝ => Complex.exp ((((V*(sign*D+p):ℝ):ℂ)*Complex.I)*(t:ℂ)) *
    farRadialAmplitude ((n:ℝ)/2+k) t
  have Hz := far_stationary_coefficient_absorb n k (mul_pos hV hD) hS hB hf ha
  have H := HC (V*(sign*D+p))
  have he : (∫ t in (1/4:ℝ)..4, (graphShellBump t : ℂ) *
        farStationaryTerm n k V D sign t a * Complex.exp ((((V*p:ℝ):ℂ)*Complex.I)*(t:ℂ))) =
        ∫ t in (1/4:ℝ)..4, z*f t := by
    apply intervalIntegral.integral_congr
    intro t ht
    have ht' : 0 < t := by rw [uIcc_of_le (by norm_num : (1/4:ℝ)≤4)] at ht; linarith [ht.1]
    have hx : (V*t*D) ^ (-((n:ℝ)/2+k)) =
        (V*D)^(-((n:ℝ)/2+k))*t^(-((n:ℝ)/2+k)) := by
      rw [show V*t*D=V*D*t by ring,Real.mul_rpow (by positivity) ht'.le]
    have hphase : Complex.exp ((((V*sign*D:ℝ):ℂ)*Complex.I)*(t:ℂ)) *
        Complex.exp ((((V*p:ℝ):ℂ)*Complex.I)*(t:ℂ)) =
        Complex.exp ((((V*(sign*D+p):ℝ):ℂ)*Complex.I)*(t:ℂ)) := by
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    simp only [farStationaryTerm, farRadialAmplitude,z,f,hx]
    rw [← hphase]
    push_cast
    ring
  rw [he,intervalIntegral.integral_const_mul,norm_mul]
  have hgap := abs_unbalanced_stationary_ge_half hD hd hp hs
  have hgap' : V*D/2 ≤ |V*(sign*D+p)| := by
    rw [abs_mul,abs_of_pos hV,show V*D/2=V*(D/2) by ring]
    exact mul_le_mul_of_nonneg_left hgap hV.le
  have hdecay : (1+|V*(sign*D+p)|)^(-(J:ℤ)) ≤ (1+V*D/2)^(-(J:ℤ)) := by
    rw [zpow_neg,zpow_neg,zpow_natCast,zpow_natCast]
    exact (inv_le_inv₀ (by positivity) (by positivity)).2
      (pow_le_pow_left₀ (by positivity) (add_le_add_left hgap' _) _)
  calc
    _ ≤ (B*(V*D)^(-(n:ℝ)/2)) * (C*(1+|V*(sign*D+p)|)^(-(J:ℤ))) := by
      gcongr
    _ ≤ (B*(V*D)^(-(n:ℝ)/2)) * (C*(1+V*D/2)^(-(J:ℤ))) := by
      gcongr
    _ = _ := by ring
end
end Falconer
