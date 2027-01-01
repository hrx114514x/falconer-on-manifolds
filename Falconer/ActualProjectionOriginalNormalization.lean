import Falconer.ActualSuffixProjectionFamily
import Falconer.ActualLowMaskedShellKernel

open Set MeasureTheory Metric
open scoped ENNReal
namespace Falconer
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]

/-- The original full conditional projection test uses the exact
conditional probability transported by the actual affine rescaling. -/
def originalProjectionNormalizedLaw (ρ : Measure E) (Y : Set E) (z : E) (s : ℝ) :
    Measure E := (ρ Y)⁻¹ • ((ρ.restrict Y).map (fun x => s⁻¹ • (x-z)))

theorem originalProjectionNormalizedLaw_probability
    (ρ : Measure E) [IsFiniteMeasure ρ] (Y : Set E) (hY : MeasurableSet Y)
    (z : E) (s : ℝ) (hpos : ρ Y≠0) :
    IsProbabilityMeasure (originalProjectionNormalizedLaw ρ Y z s) := by
  constructor
  unfold originalProjectionNormalizedLaw
  have hf : Measurable (fun x : E => s⁻¹ • (x-z)) := (continuous_const.smul (continuous_id.sub continuous_const)).measurable
  rw [Measure.smul_apply,smul_eq_mul,
    Measure.map_apply hf MeasurableSet.univ,
    Set.preimage_univ,Measure.restrict_apply MeasurableSet.univ,Set.univ_inter,
    ENNReal.inv_mul_cancel hpos (measure_ne_top _ _)]

/-- Normalized projection event mass is precisely the unscaled
original full conditional event divided by the original cell mass
squared; the tolerance is divided by the real spatial side. -/
theorem originalProjectionNormalized_event
    (ρ : Measure E) [IsFiniteMeasure ρ] (Y : Set E) (hY : MeasurableSet Y)
    (z : E) {s : ℝ} (hs : 0<s) (hpos : ρ Y≠0)
    (B : E→L[ℝ]ℝ) (W : ℝ) :
    let τ := originalProjectionNormalizedLaw ρ Y z s
    (τ.prod τ) {xy | |B (xy.1-xy.2)|≤W/s} =
      ((ρ Y)⁻¹)^2*(ρ.prod ρ) {xy∈Y×ˢY | |B (xy.1-xy.2)|≤W} := by
  let f := fun x : E => s⁻¹ • (x-z)
  let T := {xy : E×E | |B (xy.1-xy.2)|≤W/s}
  let S := {xy : E×E | |B (xy.1-xy.2)|≤W}
  have hT : MeasurableSet T :=
    (B.continuous.measurable.comp (measurable_fst.sub measurable_snd)).abs measurableSet_Iic
  have hS : MeasurableSet S :=
    (B.continuous.measurable.comp (measurable_fst.sub measurable_snd)).abs measurableSet_Iic
  have hf : Measurable f := (continuous_const.smul (continuous_id.sub continuous_const)).measurable
  change (((ρ Y)⁻¹ • ((ρ.restrict Y).map f)).prod
    ((ρ Y)⁻¹ • ((ρ.restrict Y).map f))) T = _
  rw [low_scaled_product_apply _ _ (ENNReal.inv_lt_top.mpr (pos_iff_ne_zero.mpr hpos)) T hT,
    Measure.map_prod_map _ _ hf hf,Measure.map_apply (hf.prodMap hf) hT]
  have he : Prod.map f f ⁻¹' T=S := by
    ext xy
    change |B (s⁻¹ • (xy.1-z)-s⁻¹ • (xy.2-z))|≤W/s ↔ |B (xy.1-xy.2)|≤W
    rw [← smul_sub,sub_sub_sub_cancel_right,map_smul,smul_eq_mul,abs_mul,abs_of_pos (inv_pos.mpr hs)]
    rw [inv_mul_eq_div,div_le_div_iff_of_pos_right hs]
  rw [he,Measure.prod_restrict,Measure.restrict_apply hS]
  congr 1
  congr 1
  ext xy
  exact and_comm

/-- Positive unscaled cell mass cancels from the comparison with
the projection-test threshold, including the strict bad-set event. -/
theorem originalProjectionNormalized_bad_iff
    (ρ : Measure E) [IsFiniteMeasure ρ] (Y : Set E) (hY : MeasurableSet Y)
    (z : E) {s : ℝ} (hs : 0<s) (hpos : ρ Y≠0)
    (B : E→L[ℝ]ℝ) (W : ℝ) (K : ℝ≥0∞) :
    K*(ρ Y)^2 < (ρ.prod ρ) {xy∈Y×ˢY | |B (xy.1-xy.2)|≤W} ↔
      K < ((originalProjectionNormalizedLaw ρ Y z s).prod
        (originalProjectionNormalizedLaw ρ Y z s)) {xy | |B (xy.1-xy.2)|≤W/s} := by
  rw [originalProjectionNormalized_event ρ Y hY z hs hpos B W]
  have hfin : ρ Y≠⊤ := measure_ne_top _ _
  have hpow : (ρ Y)^2≠0 := pow_ne_zero _ hpos
  have hpowfin : (ρ Y)^2≠⊤ := ENNReal.pow_ne_top hfin
  rw [← ENNReal.inv_pow]
  constructor
  · intro H
    apply (ENNReal.mul_lt_mul_left hpow hpowfin).mp
    rw [← mul_assoc,ENNReal.mul_inv_cancel hpow hpowfin,one_mul,mul_comm]
    exact H
  · intro H
    have HH := ENNReal.mul_lt_mul_left' hpow hpowfin H
    rw [← mul_assoc,ENNReal.mul_inv_cancel hpow hpowfin,one_mul,mul_comm] at HH
    exact HH
end
end Falconer
