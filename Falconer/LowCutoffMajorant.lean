import Falconer.LowPositiveKernel

open Set MeasureTheory
open scoped ENNReal SchwartzMap
namespace Falconer

theorem lowDistanceEnergy_le_mass {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] (u : X → ℝ) (r : ℝ) :
    lowDistanceEnergy μ u r ≤ 2 * ((μ univ).toReal)^2 := by
  have hc := norm_integral_le_of_norm_le_const (μ := μ) (C := (1:ℝ))
    (f := fun x => Real.cos (r*u x))
    (Filter.Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs]
      exact Real.abs_cos_le_one _)
  have hs := norm_integral_le_of_norm_le_const (μ := μ) (C := (1:ℝ))
    (f := fun x => Real.sin (r*u x))
    (Filter.Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs]
      exact Real.abs_sin_le_one _)
  rw [Real.norm_eq_abs] at hc hs
  simp only [one_mul, Measure.real] at hc hs
  unfold lowDistanceEnergy
  have h1 := pow_le_pow_left₀ (abs_nonneg _) hc 2
  have h2 := pow_le_pow_left₀ (abs_nonneg _) hs 2
  rw [sq_abs] at h1 h2
  linarith

theorem lowDistanceEnergy_cutoff_majorant {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] (u : X → ℝ) (hu : Measurable u)
    (χ : 𝓢(ℝ, ℂ)) (hχ₀ : ∀ r, 0 ≤ (χ r).re)
    (hχ₁ : ∀ r ∈ Icc (0:ℝ) 1, 1 ≤ (χ r).re)
    {B : ℝ} (hB : 0 < B) :
    (∫ r in (0:ℝ)..B, lowDistanceEnergy μ u r) ≤
      ∫ r, (χ (r/B)).re * lowDistanceEnergy μ u r := by
  let E := lowDistanceEnergy μ u
  let c : ℝ → ℝ := fun r => (χ (r/B)).re
  have hc : Integrable c := (χ.integrable.comp_div hB.ne').re
  have he := continuous_lowDistanceEnergy μ u hu
  have hci : Integrable (fun r => c r * E r) := by
    apply (hc.const_mul (2*((μ univ).toReal)^2)).mono'
    · exact ((show Continuous c by unfold c; fun_prop).mul he).aestronglyMeasurable
    · filter_upwards [] with r
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hχ₀ _),
        abs_of_nonneg (lowDistanceEnergy_nonneg μ u r)]
      rw [mul_comm (2 * ((μ univ).toReal)^2)]
      exact mul_le_mul_of_nonneg_left (lowDistanceEnergy_le_mass μ u r) (hχ₀ _)
  rw [intervalIntegral.integral_of_le hB.le]
  calc
    _ ≤ ∫ r in Ioc 0 B, c r * E r := by
      apply setIntegral_mono_on (he.intervalIntegrable 0 B).1 hci.integrableOn measurableSet_Ioc
      intro r hr
      apply le_mul_of_one_le_left (lowDistanceEnergy_nonneg μ u r)
      exact hχ₁ _ ⟨div_nonneg hr.1.le hB.le, (div_le_iff₀ hB).2 (by simpa using hr.2)⟩
    _ ≤ _ := setIntegral_le_integral hci (Filter.Eventually.of_forall fun r =>
      mul_nonneg (hχ₀ _) (lowDistanceEnergy_nonneg μ u r))

/-- A single fixed radial cutoff controls the whole low-frequency band
by the same quadratic physical-space kernel, without changing its scale. -/
theorem lowDistanceEnergy_low_band_kernel (χ : 𝓢(ℝ, ℂ))
    (hχ : ∀ r, (χ r).im = 0) (hχ₀ : ∀ r, 0 ≤ (χ r).re)
    (hχ₁ : ∀ r ∈ Icc (0:ℝ) 1, 1 ≤ (χ r).re) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {X : Type*} [MeasurableSpace X]
      (μ : Measure X) [IsFiniteMeasure μ] (u : X → ℝ) (hu : Measurable u)
      (B : ℝ), 0 < B →
      (∫ r in (0:ℝ)..B, lowDistanceEnergy μ (fun x => 2*Real.pi*u x) r) ≤
      ∫ p : X × X, B*C*(1+B*|u p.1-u p.2|)^(-2:ℝ) ∂μ.prod μ := by
  obtain ⟨C,hC,h⟩ := lowRadialCutoff_weightedEnergy_bound χ hχ
  refine ⟨C,hC,?_⟩
  intro X inst μ instfin u hu B hB
  exact (lowDistanceEnergy_cutoff_majorant μ _ (measurable_const.mul hu)
    χ hχ₀ hχ₁ hB).trans (h μ u hu B hB)

end Falconer
