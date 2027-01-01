import Falconer.ActualGraphAngularUniform
import Falconer.ActualGraphFourRadialSupport
import Falconer.ActualGraphShellEnergyBridge
import Falconer.ActualGraphNormalizedRawMass
import Falconer.ActualRetainedMaskedEnergy
import Falconer.ActualGraphGlobalCaps

open Set MeasureTheory Metric Filter
open scoped ContDiff ComplexConjugate ENNReal InnerProductSpace BigOperators
namespace Falconer
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The masks belong to the same original law, not to a cap-specific
renormalization: their value is independent of the auxiliary cap center. -/
theorem actualGraph_fullAnchor_mask_center_independent {L : Type*} [DecidableEq L]
    (F : FullAnchorTests L E) (n : ℕ) (i : L) (q₁ q₂ w : DirectionSphere E) :
    F.mask n i q₁ w = F.mask n i q₂ w := by
  unfold FullAnchorTests.mask
  rw [fixedVolumeDirectionMask_eq, fixedVolumeDirectionMask_eq]

/-- A null incidence of the original first-angle mask yields a
weighted endpoint transform identically zero at every held radial
frequency on the same a.e. angle set. -/
theorem actualGraphEndpointIntegral_null {S : Set E}
    (ψ : ℝ × (E × E) → ℝ) (e R : ℝ)
    (α : Measure (DirectionSphere E)) (μ : Measure S)
    [IsFiniteMeasure α] [IsFiniteMeasure μ]
    (w : DirectionSphere E → ℝ) (b : DirectionSphere E → S → ℂ)
    (hw : Measurable w) (hw₀ : ∀ q, 0  ≤  w q) (hw₁ : ∀ q, w q  ≤  1)
    (hb : Measurable (fun z : DirectionSphere E × S => b z.1 z.2))
    (hb₁ : ∀ q x, ‖b q x‖  ≤  1)
    (hn : ¬0 < incidenceMass (μ:=α) (ν:=μ) w b) :
    ∀ᵐ q ∂α, ∀ t : ℝ, (w q:ℂ)*(∫ x, actualGraphEndpoint ψ e R b q t x ∂μ)=0 := by
  have Hm : Measurable (fun z : DirectionSphere E × S => w z.1*‖b z.1 z.2‖^2) :=
    (hw.comp measurable_fst).mul (hb.norm.pow_const 2)
  have hI : Integrable (fun z : DirectionSphere E × S => w z.1*‖b z.1 z.2‖^2) (α.prod μ) := by
    apply (integrable_const (1:ℝ)).mono' Hm.aestronglyMeasurable
    filter_upwards with z
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (hw₀ _) (sq_nonneg _))]
    exact (mul_le_mul (hw₁ _) (by simpa using pow_le_pow_left₀ (norm_nonneg _) (hb₁ z.1 z.2) 2)
      (sq_nonneg _) zero_le_one).trans_eq (one_mul _)
  have hz : incidenceMass (μ:=α) (ν:=μ) w b = 0 :=
    le_antisymm (le_of_not_gt hn) (integral_nonneg (fun z=>mul_nonneg (hw₀ _) (sq_nonneg _)))
  filter_upwards [ae_ae_symbol_zero_of_incidenceMass_zero w b hw₀ hI hz] with q hq t
  by_cases h : w q=0
  · simp [h]
  · have hE : (fun x => actualGraphEndpoint ψ e R b q t x) =ᵐ[μ] 0 := by
      filter_upwards [hq (lt_of_le_of_ne (hw₀ q) (Ne.symm h))] with x hx
      simp [actualGraphEndpoint,hx]
    rw [integral_congr_ae hE]; simp

/-- Null incidence in any of the four actual original one-angle
masks makes the full cap-pair weighted Fourier edge exactly zero. -/
theorem actualGraphFourTransforms_null_actual {S : Set E}
    (ψ : ℝ × (E × E) → ℝ) (e R : ℝ)
    (α : Measure (DirectionSphere E)) (μ₁ μ₂ ν₁ ν₂ : Measure S)
    [IsFiniteMeasure α] [IsFiniteMeasure μ₁] [IsFiniteMeasure μ₂]
    [IsFiniteMeasure ν₁] [IsFiniteMeasure ν₂]
    (w₁ w₂ : DirectionSphere E→ℝ) (b₁ b₂ c₁ c₂ : DirectionSphere E→S→ℂ)
    (hw₁ : Measurable w₁) (hw₂ : Measurable w₂)
    (hw₁₀ : ∀ q, 0 ≤ w₁ q) (hw₂₀ : ∀ q, 0 ≤ w₂ q)
    (hw₁₁ : ∀ q,w₁ q ≤ 1) (hw₂₁ : ∀ q,w₂ q ≤ 1)
    (hb₁ : Measurable (fun z : DirectionSphere E × S => b₁ z.1 z.2))
    (hb₂ : Measurable (fun z : DirectionSphere E × S => b₂ z.1 z.2))
    (hc₁ : Measurable (fun z : DirectionSphere E × S => c₁ z.1 z.2))
    (hc₂ : Measurable (fun z : DirectionSphere E × S => c₂ z.1 z.2))
    (hb₁₁ : ∀ q x,‖b₁ q x‖ ≤ 1) (hb₂₁ : ∀ q x,‖b₂ q x‖ ≤ 1)
    (hc₁₁ : ∀ q x,‖c₁ q x‖ ≤ 1) (hc₂₁ : ∀ q x,‖c₂ q x‖ ≤ 1)
    (hn : ¬(0 < incidenceMass (μ:=α) (ν:=μ₁) w₁ b₁ ∧
      0 < incidenceMass (μ:=α) (ν:=μ₂) w₂ b₂ ∧
      0 < incidenceMass (μ:=α) (ν:=ν₁) w₁ c₁ ∧
      0 < incidenceMass (μ:=α) (ν:=ν₂) w₂ c₂)) :
    actualGraphFourTransforms ψ e R (α.prod α) μ₁ μ₂ ν₁ ν₂
      (fun q=>((w₁ q.1*w₂ q.2:ℝ):ℂ)) b₁ b₂ c₁ c₂=0 := by
  let ρ := volume.restrict (Ioc (1/4:ℝ) 4)
  have lift₁ {P : DirectionSphere E→Prop} (h : ∀ᵐ q ∂α,P q) :
      ∀ᵐ p ∂(α.prod α).prod ρ,P p.1.1 :=
    (Measure.quasiMeasurePreserving_fst (μ:=α.prod α) (ν:=ρ)).tendsto_ae.eventually
      ((Measure.quasiMeasurePreserving_fst (μ:=α) (ν:=α)).tendsto_ae.eventually h)
  have lift₂ {P : DirectionSphere E→Prop} (h : ∀ᵐ q ∂α,P q) :
      ∀ᵐ p ∂(α.prod α).prod ρ,P p.1.2 :=
    (Measure.quasiMeasurePreserving_fst (μ:=α.prod α) (ν:=ρ)).tendsto_ae.eventually
      ((Measure.quasiMeasurePreserving_snd (μ:=α) (ν:=α)).tendsto_ae.eventually h)
  unfold actualGraphFourTransforms
  apply integral_eq_zero_of_ae
  by_cases h₁ : ¬0 < incidenceMass (μ:=α) (ν:=μ₁) w₁ b₁
  · filter_upwards [lift₁ (actualGraphEndpointIntegral_null ψ e R α μ₁ w₁ b₁ hw₁ hw₁₀ hw₁₁ hb₁ hb₁₁ h₁)] with p hp
    rcases mul_eq_zero.mp (hp p.2) with h|h
    · simp [Complex.ofReal_mul,h]
    · simp [h]
  by_cases h₂ : ¬0 < incidenceMass (μ:=α) (ν:=μ₂) w₂ b₂
  · filter_upwards [lift₂ (actualGraphEndpointIntegral_null ψ e R α μ₂ w₂ b₂ hw₂ hw₂₀ hw₂₁ hb₂ hb₂₁ h₂)] with p hp
    rcases mul_eq_zero.mp (hp p.2) with h|h
    · simp [Complex.ofReal_mul,h]
    · simp [h]
  by_cases h₃ : ¬0 < incidenceMass (μ:=α) (ν:=ν₁) w₁ c₁
  · filter_upwards [lift₁ (actualGraphEndpointIntegral_null ψ e R α ν₁ w₁ c₁ hw₁ hw₁₀ hw₁₁ hc₁ hc₁₁ h₃)] with p hp
    rcases mul_eq_zero.mp (hp p.2) with h|h
    · simp [Complex.ofReal_mul,h]
    · simp [h]
  have h₄ : ¬0 < incidenceMass (μ:=α) (ν:=ν₂) w₂ c₂ := fun h=>hn ⟨not_not.mp h₁,not_not.mp h₂,not_not.mp h₃,h⟩
  filter_upwards [lift₂ (actualGraphEndpointIntegral_null ψ e R α ν₂ w₂ c₂ hw₂ hw₂₀ hw₂₁ hc₂ hc₂₁ h₄)] with p hp
  rcases mul_eq_zero.mp (hp p.2) with h|h
  · simp [Complex.ofReal_mul,h]
  · simp [h]

end
end Falconer
