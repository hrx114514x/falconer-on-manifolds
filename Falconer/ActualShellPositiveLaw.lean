import Falconer.ActualShellTargetEnergy
import Falconer.LowPositiveKernel
import Falconer.ActualNearShellTransform

open Set MeasureTheory Filter
open scoped ENNReal
namespace Falconer
noncomputable section
variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

/-- Positive distance law of the very same weighted pairs that appear
in the physical stationary transform. The model mass factors are
outside the endpoint measures, rather than reconditioning on
selected pairs. -/
def shellPositiveDistanceLaw (μ : Measure X) (ν : Measure Y)
    (D : X×Y→ℝ) (b : X×Y→ℝ) (n : ℕ) (P M₁ M₂ : ℝ) : Measure ℝ :=
  ((μ.prod ν).withDensity (fun z => ENNReal.ofReal ((P*D z)^(-(n:ℝ)/2)*b z/(M₁*M₂)))).map D

theorem shellPositiveDistanceLaw_finite (μ : Measure X) (ν : Measure Y)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (D : X×Y→ℝ) (b : X×Y→ℝ) (hD : Measurable D) (hb : Measurable b) (n : ℕ)
    {P M₁ M₂ d₀ B : ℝ} (hP : 0<P) (hM₁ : 0<M₁) (hM₂ : 0<M₂) (hd₀ : 0<d₀) (hB : 0≤B)
    (hbound : ∀ᵐ z ∂μ.prod ν, d₀≤P*D z ∧ 0≤b z ∧ b z≤B) :
    IsFiniteMeasure (shellPositiveDistanceLaw μ ν D b n P M₁ M₂) := by
  let c := ENNReal.ofReal (d₀^(-(n:ℝ)/2)*B/(M₁*M₂))
  let w := fun z => ENNReal.ofReal ((P*D z)^(-(n:ℝ)/2)*b z/(M₁*M₂))
  have hw : Measurable w := ENNReal.measurable_ofReal.comp (((measurable_const.mul hD).pow_const _).mul hb |>.div_const _)
  have hwle : ∀ᵐ z ∂μ.prod ν, w z≤c := by
    filter_upwards [hbound] with z hz
    apply ENNReal.ofReal_le_ofReal
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact mul_le_mul (Real.rpow_le_rpow_of_nonpos hd₀ hz.1 (by linarith [Nat.cast_nonneg (α:=ℝ) n])) hz.2.2
      hz.2.1 (Real.rpow_nonneg hd₀.le _)
  constructor
  unfold shellPositiveDistanceLaw
  rw [Measure.map_apply hD MeasurableSet.univ,preimage_univ,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ]
  exact (lintegral_mono_ae hwle).trans_lt (by rw [lintegral_const]; exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _))

theorem shellPositiveDistanceLaw_transform (μ : Measure X) (ν : Measure Y)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (D : X×Y→ℝ) (b : X×Y→ℝ) (hD : Measurable D) (hb : Measurable b) (n : ℕ)
    {P M₁ M₂ : ℝ} (hP : 0<P) (hM₁ : 0<M₁) (hM₂ : 0<M₂)
    (hbound : ∀ᵐ z ∂μ.prod ν, 0≤D z ∧ 0≤b z) (r : ℝ) :
    (∫ y, realPhaseExp r y ∂shellPositiveDistanceLaw μ ν D b n P M₁ M₂) =
      shellPhysicalTargetAggregate μ ν D (fun z => (b z:ℂ)) n P r / ((M₁*M₂:ℝ):ℂ) := by
  let w := fun z => ENNReal.ofReal ((P*D z)^(-(n:ℝ)/2)*b z/(M₁*M₂))
  have hw : Measurable w := ENNReal.measurable_ofReal.comp (((measurable_const.mul hD).pow_const _).mul hb |>.div_const _)
  have hm : Measurable (realPhaseExp r) := by unfold realPhaseExp; fun_prop
  unfold shellPositiveDistanceLaw shellPhysicalTargetAggregate
  rw [integral_map hD.aemeasurable hm.aestronglyMeasurable,
    integral_withDensity_eq_integral_toReal_smul hw (Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top))]
  rw [← integral_div]
  apply integral_congr_ae
  filter_upwards [hbound] with z hz
  unfold w shellPhysicalDistanceTarget
  rw [ENNReal.toReal_ofReal (div_nonneg (mul_nonneg (Real.rpow_nonneg (mul_nonneg hP.le hz.1) _) hz.2) (mul_nonneg hM₁.le hM₂.le)),
    Complex.real_smul,Complex.ofReal_div,Complex.ofReal_mul]
  ring

theorem shell_distance_fourier_norm_sq {A : Type*} [MeasurableSpace A]
    (μ : Measure A) [IsFiniteMeasure μ] (D : A→ℝ) (hD : Measurable D) (r : ℝ) :
    ‖∫ z, realPhaseExp r (D z) ∂μ‖^2 = lowDistanceEnergy μ D r := by
  have hm : Measurable (fun z => realPhaseExp r (D z)) := by unfold realPhaseExp; fun_prop
  have hi : Integrable (fun z => realPhaseExp r (D z)) μ := by
    apply (integrable_const (1:ℝ)).mono' hm.aestronglyMeasurable
    exact Eventually.of_forall fun z => (norm_realPhaseExp _ _).le
  have hre := integral_re hi
  have him := integral_im hi
  change (∫ z, (realPhaseExp r (D z)).re ∂μ) = (∫ z, realPhaseExp r (D z) ∂μ).re at hre
  change (∫ z, (realPhaseExp r (D z)).im ∂μ) = (∫ z, realPhaseExp r (D z) ∂μ).im at him
  rw [Complex.sq_norm,Complex.normSq_apply,←hre,←him,lowDistanceEnergy]
  simp_rw [realPhaseExp,Complex.exp_re,Complex.exp_im,Complex.mul_re,Complex.mul_im]
  simp
  ring

theorem shellPositiveDistanceLaw_energy (μ : Measure X) (ν : Measure Y)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (D : X×Y→ℝ) (b : X×Y→ℝ) (hD : Measurable D) (hb : Measurable b) (n : ℕ)
    {P M₁ M₂ d₀ B : ℝ} (hP : 0<P) (hM₁ : 0<M₁) (hM₂ : 0<M₂) (hd₀ : 0<d₀) (hB : 0≤B)
    (hbound : ∀ᵐ z ∂μ.prod ν, d₀≤P*D z ∧ 0≤b z ∧ b z≤B) (r : ℝ) :
    lowDistanceEnergy (shellPositiveDistanceLaw μ ν D b n P M₁ M₂) id r =
      ‖shellPhysicalTargetAggregate μ ν D (fun z => (b z:ℂ)) n P r / ((M₁*M₂:ℝ):ℂ)‖^2 := by
  letI := shellPositiveDistanceLaw_finite μ ν D b hD hb n hP hM₁ hM₂ hd₀ hB hbound
  rw [← shell_distance_fourier_norm_sq _ id measurable_id r]
  have hh : ∀ᵐ z ∂μ.prod ν, 0≤D z ∧ 0≤b z := hbound.mono (fun z hz =>
    ⟨(pos_of_mul_pos_right (hd₀.trans_le hz.1) hP.le).le,hz.2.1⟩)
  change ‖∫ z, realPhaseExp r z ∂shellPositiveDistanceLaw μ ν D b n P M₁ M₂‖^2 = _
  rw [shellPositiveDistanceLaw_transform μ ν D b hD hb n hP hM₁ hM₂ hh]

end
end Falconer
