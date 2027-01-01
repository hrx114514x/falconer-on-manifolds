import Falconer.ActualOuterPhysicalFourier
import Falconer.ActualChargedOriginalBesov
open Set MeasureTheory Filter
open scoped ENNReal
namespace Falconer
noncomputable section
/-- Fourier coordinate multiplication is exact, including the
Mathlib 2π convention. -/
theorem spatialMeasureFourier_map_mul_real (μ:Measure ℝ) (a r:ℝ) :
    spatialMeasureFourier (μ.map (fun x=>a*x)) r=spatialMeasureFourier μ (a*r) := by
  rw [smoothPatch_physical_fourier,smoothPatch_physical_fourier]
  have hφ : Measurable (realPhaseExp (-2*Real.pi*r)) := by unfold realPhaseExp; fun_prop
  have hm:Measurable (fun x:ℝ=>a*x) := measurable_const.mul measurable_id
  rw [integral_map hm.aemeasurable hφ.aestronglyMeasurable]
  apply integral_congr_ae
  filter_upwards with x
  unfold realPhaseExp
  congr 1
  push_cast
  ring
/-- Restore a positive distance dilation after the fixed-frequency
coordinate correction. Both L¹ translation modulus and pointwise
Fourier power decay survive at the same positive exponent. -/
theorem ActualBesovPowerLaw.map_mul_ge_one
    (μ:Measure ℝ) (a:ℝ) (ha:1≤a) (hμ:ActualBesovPowerLaw μ) :
    ActualBesovPowerLaw (μ.map (fun x=>a*x)) := by
  obtain ⟨θ,hθ,hθ',f,hfm,hfi,hfn,hμf,D,C,hD,hC,hmod,hdec⟩ := hμ
  have ha':0<a := zero_lt_one.trans_le ha
  have hai:0<a⁻¹ := inv_pos.mpr ha'
  let g := fun x:ℝ=>a⁻¹*f (a⁻¹*x)
  have hgm : Measurable g := measurable_const.mul (hfm.comp (measurable_const.mul measurable_id))
  have hgi : Integrable g := ((integrable_comp_mul_left_iff f hai.ne').mpr hfi).const_mul _
  have hgn : ∀ x,0≤g x := fun x=>mul_nonneg hai.le (hfn _)
  have hgEq : μ.map (fun x=>a*x)=volume.withDensity (fun x=>ENNReal.ofReal (g x)) := by
    let u := fun x:ℝ=>ENNReal.ofReal (f (a⁻¹*x))
    have hu:Measurable u := (hfm.comp (measurable_const.mul measurable_id)).ennreal_ofReal
    have hcomp : (fun x=>ENNReal.ofReal (f x))=u∘(fun x=>a*x) := by
      funext x
      dsimp [u]
      rw [←mul_assoc,inv_mul_cancel₀ ha'.ne',one_mul]
    have hm : Measurable (fun x:ℝ=>a*x) := measurable_const.mul measurable_id
    rw [hμf,hcomp,actualLow_map_withDensity volume (fun x:ℝ=>a*x) hm u hu,
      Real.map_volume_mul_left ha'.ne',abs_of_pos hai,withDensity_smul_measure,←withDensity_smul _ hu]
    congr 1
    funext x
    simp only [g,u,Pi.smul_apply,smul_eq_mul,ENNReal.ofReal_mul hai.le]
  refine ⟨θ,hθ,hθ',g,hgm,hgi,hgn,hgEq,D,C,hD,hC,?_,?_⟩
  · intro h
    have hEq : (fun x:ℝ=>|g (x+h)-g x|)=
      fun x=>a⁻¹*|(fun y=>f (y+a⁻¹*h)-f y) (a⁻¹*x)| := by
      funext x
      dsimp [g]
      rw [mul_add,←mul_sub,abs_mul,abs_of_pos hai]
    rw [hEq,integral_const_mul]
    let k := fun y:ℝ=>|f (y+a⁻¹*h)-f y|
    change a⁻¹*(∫ x:ℝ,k (a⁻¹*x))≤D*|h|^θ
    rw [Measure.integral_comp_inv_mul_left k a,abs_of_pos ha',smul_eq_mul,←mul_assoc,inv_mul_cancel₀ ha'.ne',one_mul]
    refine (hmod (a⁻¹*h)).trans ?_
    rw [abs_mul,abs_of_pos hai]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity)
      (mul_le_of_le_one_left (abs_nonneg h) ((inv_le_one₀ ha').mpr ha)) hθ.le) hD
  · intro r
    rw [spatialMeasureFourier_map_mul_real]
    refine (hdec (a*r)).trans ?_
    apply mul_le_mul_of_nonneg_left _ hC
    apply Real.rpow_le_rpow_of_nonpos (by positivity) _ (by linarith)
    rw [abs_mul,abs_of_pos ha']
    linarith only [le_mul_of_one_le_left (abs_nonneg r) ha]
/-- The actual shifted physical Fourier shell is exactly the
ordinary dyadic Mathlib shell of the same original law pushed
by x ↦ x/(2π). No N, mask, class or frequency band is reindexed. -/
theorem actual_shifted_shell_map_eq (law:Measure ℝ) (R:ℝ) :
    (∫⁻ r in Icc (R/2) (2*R),ENNReal.ofReal
      (‖spatialMeasureFourier (law.map (fun x=>(2*Real.pi)⁻¹*x)) r‖^2)) =
    ∫⁻ r in Icc (R/2) (2*R),‖∫ x,realPhaseExp r x ∂law‖ₑ^2 := by
  have ha : 0<2*Real.pi := by positivity
  apply lintegral_congr
  intro r
  rw [spatialMeasureFourier_map_mul_real,smoothPatch_physical_fourier,
    show -2*Real.pi*((2*Real.pi)⁻¹*r)= -r by field_simp [Real.pi_ne_zero]; ring,
    ENNReal.ofReal_pow (norm_nonneg _),ofReal_norm_eq_enorm,positive_physical_fourier_enorm_sign]
end
end Falconer
