import Falconer.ActualFarPolynomialKernel

open Set MeasureTheory
open scoped ENNReal Interval BigOperators
namespace Falconer
noncomputable section

/-- The two actual angular stationary polynomials have outer cross
energy bounded by the geometric mean of the original two distance
bin self-collisions. Coefficients may depend on the original pair
and angular masks; their derivative order is already paid at the
physical frequency. No density hypothesis is used. -/
theorem far_stationary_polynomial_energy_ae
    {I₁ I₂ X Y : Type*} [Fintype I₁] [Fintype I₂] [MeasurableSpace X] [MeasurableSpace Y]
    (n : ℕ) (k : I₁ → ℕ) (l : I₂ → ℕ)
    (α : Measure X) (β : Measure Y) [IsFiniteMeasure α] [IsFiniteMeasure β]
    (D₁ : X → ℝ) (D₂ : Y → ℝ) (h₁ : Measurable D₁) (h₂ : Measurable D₂) :
    ∃ C ≥ (0:ℝ), ∀ {V P c S B₁ B₂ : ℝ}
      (sign₁ : I₁ → ℝ) (sign₂ : I₂ → ℝ) (a₁ : X → I₁ → ℂ) (a₂ : Y → I₂ → ℂ),
      0 < V → 0 < P → 0 < c → 1 ≤ S → 0 ≤ B₁ → 0 ≤ B₂ →
      (∀ᵐ p ∂α.prod β, c/P ≤ D₁ p.1 ∧ c/P ≤ D₂ p.2 ∧
        S^2 ≤ V*D₁ p.1 ∧ S^2 ≤ V*D₂ p.2 ∧
        (∀ i, ‖a₁ p.1 i‖ ≤ B₁*S^(k i+k i)) ∧ (∀ i, ‖a₂ p.2 i‖ ≤ B₂*S^(l i+l i))) →
      (∀ i, sign₁ i = 1 ∨ sign₁ i = -1) → (∀ i, sign₂ i = 1 ∨ sign₂ i = -1) →
      (∫⁻ p : X × Y, ‖∫ t in (1/4:ℝ)..4, (graphShellBump t:ℂ) *
        (∑ i, farStationaryTerm n (k i) V (D₁ p.1) (sign₁ i) t (a₁ p.1 i)) *
        (∑ i, farStationaryTerm n (l i) V (D₂ p.2) (sign₂ i) t (a₂ p.2 i))‖ₑ ∂α.prod β) ≤
        ENNReal.ofReal (C*(B₁*B₂)*(c^(-(n:ℝ))*(V/P)^(-(n:ℝ)))) *
        (((α.prod α) (Prod.map D₁ D₁ ⁻¹' TranslatedBinCollision.collision V⁻¹ 1 0))^(1/2:ℝ) *
          ((β.prod β) (Prod.map D₂ D₂ ⁻¹' TranslatedBinCollision.collision V⁻¹ 1 0))^(1/2:ℝ)) := by
  obtain ⟨C,hC,HC⟩ := far_stationary_polynomial_pair n k l
  let M := ∑' j : ℤ, TranslatedBinCollision.offsetWeight j
  have hM : 0 ≤ M := tsum_nonneg TranslatedBinCollision.offsetWeight_nonneg
  refine ⟨C*M,mul_nonneg hC hM,?_⟩
  intro V P c S B₁ B₂ s₁ s₂ a₁ a₂ hV hP hc hS hB₁ hB₂ hfull hs₁ hs₂
  let K := C*(B₁*B₂)*(c^(-(n:ℝ))*(V/P)^(-(n:ℝ)))
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have H := TranslatedBinCollision.kernel_pushforward_bound (inv_pos.mpr hV) α β D₁ D₂ h₁ h₂
  refine (lintegral_mono_ae (g := fun p : X × Y => ENNReal.ofReal K * ENNReal.ofReal (TranslatedBinCollision.collisionKernel V⁻¹ (Prod.map D₁ D₂ p))) (hfull.mono (fun p hp => ?_))).trans ?_
  · rw [← ofReal_norm_eq_enorm]
    obtain ⟨hd₁,hd₂,hf₁,hf₂,ha₁,ha₂⟩ := hp
    have h := ENNReal.ofReal_le_ofReal (HC s₁ s₂ (a₁ p.1) (a₂ p.2)
      hV hP hc hd₁ hd₂ hS hf₁ hf₂ hB₁ hB₂ ha₁ ha₂ hs₁ hs₂)
    change _ ≤ ENNReal.ofReal K * ENNReal.ofReal _
    rw [← ENNReal.ofReal_mul hK]
    exact h
  · rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine (mul_le_mul_left' H _).trans_eq ?_
    rw [← mul_assoc,← ENNReal.ofReal_mul hK]
    congr 2
    dsimp [K,M]
    ring
end
end Falconer
