import Falconer.ActualFarRadialKernel
import Falconer.TranslatedBinCollision
import Falconer.ActualDescentLosses

/-! Connect the two-sign physical stationary radial kernel with the
actual positive pushforward bin measures. No density is assumed
for either original internal distance law. -/
open Set MeasureTheory
open scoped ENNReal Interval
namespace Falconer
noncomputable section

/-- The actual fixed-order radial shell kernel for either stationary
sign is bounded by the same summable difference kernel of the two
true positive geodesic lengths. -/
theorem far_radial_difference_kernel (s : ℝ) :
    ∃ C ≥ (0:ℝ), ∀ {V D₁ D₂ sign₁ sign₂ : ℝ}, 0 < V →
      0 ≤ D₁ → 0 ≤ D₂ →
      (sign₁ = 1 ∨ sign₁ = -1) → (sign₂ = 1 ∨ sign₂ = -1) →
      ‖∫ t in (1/4:ℝ)..4,
        Complex.exp ((((V*(sign₁*D₁+sign₂*D₂):ℝ):ℂ)*Complex.I)*(t:ℂ)) *
        farRadialAmplitude s t‖ ≤
        C*TranslatedBinCollision.collisionKernel V⁻¹ (D₁,D₂) := by
  obtain ⟨C,hC,HC⟩ := farRadialKernel_order s 2
  refine ⟨C,hC,?_⟩
  intro V D₁ D₂ sign₁ sign₂ hV hD₁ hD₂ hs₁ hs₂
  have H := HC (V*(sign₁*D₁+sign₂*D₂))
  have hgap := abs_stationary_pair_ge_gap hD₁ hD₂ hs₁ hs₂
  have habs : |D₁-D₂|/V⁻¹ ≤ |V*(sign₁*D₁+sign₂*D₂)| := by
    rw [abs_mul,abs_of_pos hV,div_inv_eq_mul]
    rw [mul_comm |D₁-D₂|]
    exact mul_le_mul_of_nonneg_left hgap hV.le
  refine H.trans ?_
  apply mul_le_mul_of_nonneg_left _ hC
  unfold TranslatedBinCollision.collisionKernel
  simp only
  rw [zpow_neg,zpow_natCast,one_div]
  apply inv_le_inv₀ (by positivity) (by positivity) |>.2
  exact pow_le_pow_left₀ (by positivity) (add_le_add_left habs _) _

/-- For true measurable internal distance functions, whose values
are nonnegative, integrate the norm of the radial kernel against
the original product laws. The cross-collision cost is the geometric
mean of their self-collisions at width 1/V. -/
theorem far_radial_pushforward_energy
    {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (D₁ : X → ℝ) (D₂ : Y → ℝ) (h₁ : Measurable D₁) (h₂ : Measurable D₂)
    (hD₁ : ∀ x, 0 ≤ D₁ x) (hD₂ : ∀ y, 0 ≤ D₂ y) (s : ℝ) :
    ∃ C ≥ (0:ℝ), ∀ {V s₁ s₂ : ℝ}, 0 < V →
      (s₁ = 1 ∨ s₁ = -1) → (s₂ = 1 ∨ s₂ = -1) →
      (∫⁻ p : X × Y, ‖∫ t in (1/4:ℝ)..4,
        Complex.exp ((((V*(s₁*D₁ p.1+s₂*D₂ p.2):ℝ):ℂ)*Complex.I)*(t:ℂ)) *
          farRadialAmplitude s t‖ₑ ∂μ.prod ν) ≤
        ENNReal.ofReal C *
        (((μ.prod μ) (Prod.map D₁ D₁ ⁻¹' TranslatedBinCollision.collision V⁻¹ 1 0))^(1/2:ℝ) *
          ((ν.prod ν) (Prod.map D₂ D₂ ⁻¹' TranslatedBinCollision.collision V⁻¹ 1 0))^(1/2:ℝ)) := by
  obtain ⟨C,hC,HC⟩ := far_radial_difference_kernel s
  let M := ∑' j : ℤ, TranslatedBinCollision.offsetWeight j
  have hM : 0 ≤ M := tsum_nonneg TranslatedBinCollision.offsetWeight_nonneg
  refine ⟨C*M,mul_nonneg hC hM,?_⟩
  intro V s₁ s₂ hV hs₁ hs₂
  have H := TranslatedBinCollision.kernel_pushforward_bound (inv_pos.mpr hV) μ ν D₁ D₂ h₁ h₂
  refine (lintegral_mono (g := fun p : X × Y => ENNReal.ofReal C * ENNReal.ofReal (TranslatedBinCollision.collisionKernel V⁻¹ (Prod.map D₁ D₂ p))) (fun p => ?_)).trans ?_
  · rw [← ofReal_norm_eq_enorm]
    have h := ENNReal.ofReal_le_ofReal (HC hV (hD₁ p.1) (hD₂ p.2) hs₁ hs₂)
    rw [ENNReal.ofReal_mul hC] at h
    exact h
  · rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,ENNReal.ofReal_mul hC]
    exact (mul_le_mul_left' H _).trans_eq (by simp [M,mul_assoc])

end
end Falconer
