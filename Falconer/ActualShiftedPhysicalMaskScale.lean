import Falconer.ActualPositivePreparedVariableWeightedMask
import Falconer.ActualOuterPhysicalFourier
import Falconer.ActualLiteralOuterNonunitScale
open Set MeasureTheory Metric Filter
open scoped ENNReal
namespace Falconer
noncomputable section
/-- The temporary distance coordinate exactly removes the fixed 2π
Fourier convention; it never changes the metric, stationary angle,
class labels, masks or dyadic depth. -/
def shiftedPhysicalDistance {X:Type*} (D:X→ℝ) : X→ℝ := fun x=>(2*Real.pi)⁻¹*D x

theorem shiftedPhysicalDistance_measurable {X:Type*} [MeasurableSpace X]
    {D:X→ℝ} (hD:Measurable D) : Measurable (shiftedPhysicalDistance D) :=
  measurable_const.mul hD
theorem actual_unshift_distance_AC {X:Type*} [MeasurableSpace X]
    (m:Measure X) (D:X→ℝ) (hD:Measurable D)
    (h:(m.map (shiftedPhysicalDistance D))≪volume) : m.map D≪volume := by
  have ha : 0<2*Real.pi := by positivity
  have hmul : Measurable (fun y:ℝ=>(2*Real.pi)*y) := measurable_const.mul measurable_id
  have H := h.map hmul
  rw [Measure.map_map hmul (shiftedPhysicalDistance_measurable hD),
    Real.map_volume_mul_left ha.ne'] at H
  have heq : (fun y:ℝ=>(2*Real.pi)*y)∘shiftedPhysicalDistance D=D := by
    funext x
    change (2*Real.pi)*((2*Real.pi)⁻¹*D x)=D x
    rw [←mul_assoc,mul_inv_cancel₀ ha.ne',one_mul]
  rw [heq] at H
  exact H.trans Measure.smul_absolutelyContinuous

/-- Exact physical-frequency change of a nonnegative original
distance law; only the fixed distance-power normalization changes. -/
theorem shellPhysicalTargetAggregate_distance_mul
    {X Y:Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ:Measure X) (ν:Measure Y) (D:X×Y→ℝ) (amp:X×Y→ℂ) (n:ℕ)
    {a:ℝ} (ha:0<a) (hD:∀ᵐ p ∂μ.prod ν,0≤D p) (r:ℝ) :
    shellPhysicalTargetAggregate μ ν (fun p=>a*D p) amp n 1 r =
      ((a^(-(n:ℝ)/2):ℝ):ℂ)*shellPhysicalTargetAggregate μ ν D amp n 1 (a*r) := by
  unfold shellPhysicalTargetAggregate
  rw [←integral_const_mul]
  apply integral_congr_ae
  filter_upwards [hD] with p hp
  unfold shellPhysicalDistanceTarget
  rw [one_mul,one_mul,Real.mul_rpow ha.le hp,Complex.ofReal_mul]
  have hphase : realPhaseExp r (a*D p)=realPhaseExp (a*r) (D p) := by
    rw [mul_comm a r,realPhaseExp_freq_mul]
  rw [hphase]
  ring

/-- Positive fixed-frequency rescaling of a true nonnegative
physical shell, with the exact Jacobian and no dyadic reindexing. -/
theorem lintegral_physical_shell_mul_inv
    (f:ℝ→ℝ≥0∞) (hf:Measurable f) {a R:ℝ} (ha:0<a) :
    (∫⁻ r in Icc (a*R/2) (2*(a*R)), f (a⁻¹*r))=
      ENNReal.ofReal a*(∫⁻ r in Icc (R/2) (2*R),f r) := by
  rw [←lintegral_indicator measurableSet_Icc]
  have heq : (fun r:ℝ=>(Icc (a*R/2) (2*(a*R))).indicator (fun t=>f (a⁻¹*t)) r)=
      fun r=>(Icc (R/2) (2*R)).indicator f (a⁻¹*r) := by
    funext r
    have hmem : r∈Icc (a*R/2) (2*(a*R))↔a⁻¹*r∈Icc (R/2) (2*R) := by
      rw [mem_Icc,mem_Icc,inv_mul_eq_div]
      constructor
      · intro h
        exact ⟨(le_div_iff₀ ha).mpr (by linarith [h.1]),(div_le_iff₀ ha).mpr (by linarith [h.2])⟩
      · intro h
        exact ⟨by linarith [(le_div_iff₀ ha).mp h.1],by linarith [(div_le_iff₀ ha).mp h.2]⟩
    by_cases hr:r∈Icc (a*R/2) (2*(a*R))
    · rw [indicator_of_mem hr,indicator_of_mem (hmem.mp hr)]
    · rw [indicator_of_not_mem hr,indicator_of_not_mem (fun h=>hr (hmem.mpr h))]
  rw [heq]
  have hm : Measurable (fun r:ℝ=>a⁻¹*r) := measurable_const.mul measurable_id
  rw [←lintegral_map (hf.indicator measurableSet_Icc) hm,
    Real.map_volume_mul_left (inv_ne_zero ha.ne'),inv_inv,abs_of_pos ha,
    lintegral_smul_measure,smul_eq_mul,lintegral_indicator measurableSet_Icc]

theorem shellPhysicalTargetEnergy_shifted
    {X Y:Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ:Measure X) (ν:Measure Y) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (D:X×Y→ℝ) (hD:Measurable D) (amp:X×Y→ℂ) (hamp:Measurable amp) (n:ℕ)
    (hDpos:∀ᵐ p ∂μ.prod ν,0≤D p) (R:ℝ) :
    (∫⁻ r in Icc ((2*Real.pi*R)/2) (2*(2*Real.pi*R)),
      ‖shellPhysicalTargetAggregate μ ν (shiftedPhysicalDistance D) amp n 1 r‖ₑ^2)=
    ENNReal.ofReal ((2*Real.pi)*(2*Real.pi)⁻¹^(-(n:ℝ))) *
    (∫⁻ r in Icc (R/2) (2*R),‖shellPhysicalTargetAggregate μ ν D amp n 1 r‖ₑ^2) := by
  let a := 2*Real.pi
  have ha : 0<a := by positivity
  have hai : 0<a⁻¹ := inv_pos.mpr ha
  let f := fun r=>‖shellPhysicalTargetAggregate μ ν D amp n 1 r‖ₑ^2
  have hf : Measurable f := (shellPhysical_target_aggregate_measurable μ ν D amp hD hamp n 1).enorm.pow_const _
  have hn : ‖((a⁻¹^(-(n:ℝ)/2):ℝ):ℂ)‖ₑ^2=ENNReal.ofReal (a⁻¹^(-(n:ℝ))) := by
    rw [←ofReal_norm_eq_enorm,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.rpow_nonneg hai.le _),
      ←ENNReal.ofReal_pow (by positivity),←Real.rpow_natCast,←Real.rpow_mul hai.le]
    congr 2
    push_cast
    ring
  change (∫⁻ r in Icc (a*R/2) (2*(a*R)),‖shellPhysicalTargetAggregate μ ν (fun p=>a⁻¹*D p) amp n 1 r‖ₑ^2)=_
  simp_rw [shellPhysicalTargetAggregate_distance_mul μ ν D amp n hai hDpos,enorm_mul,mul_pow,hn]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  change ENNReal.ofReal (a⁻¹^(-(n:ℝ)))*(∫⁻ r in Icc (a*R/2) (2*(a*R)), f (a⁻¹*r))=_
  rw [lintegral_physical_shell_mul_inv f hf ha,←mul_assoc,mul_comm (ENNReal.ofReal (a⁻¹^(-(n:ℝ)))) (ENNReal.ofReal a),
    ←ENNReal.ofReal_mul ha.le]
end
end Falconer
