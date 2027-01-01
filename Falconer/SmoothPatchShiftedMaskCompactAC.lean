import Falconer.SmoothPatchPreparedMaskShell
import Falconer.ActualShiftedPhysicalMaskScale
open Set Metric MeasureTheory Filter
open scoped ENNReal
namespace Falconer
noncomputable section
/-- The actual positive compact phase gives a true weighted law in
the fixed shifted distance coordinate. Absolute continuity of this
masked shell transfers to the original unscaled distance law. -/
theorem smoothPatch_shifted_mask_original_AC_of_compact
    {E : Type*} [MetricSpace E] [MeasurableSpace E] [BorelSpace E]
    (μ ν : Measure E) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (A B : Set E) (hA : IsCompact A) (hB : IsCompact B)
    (hμ : μ Aᶜ=0) (hν : ν Bᶜ=0)
    (D : E×E→ℝ) (hD : Measurable D) (hDcont : ContinuousOn D (A×ˢB))
    (hDpos : ∀ p∈A×ˢB,0<D p) (nθ:ℝ) (hnθ:0≤nθ) (G : ℕ→Set (E×E))
    (hMask : SmoothPatchPreparedMaskShell
      (((μ.prod ν).restrict (A×ˢB)).withDensity (fun p=>ENNReal.ofReal ((shiftedPhysicalDistance D p)^(-nθ/2))))
      (shiftedPhysicalDistance D) G) :
    (μ.prod ν).map D≪volume := by
  let D' := shiftedPhysicalDistance D
  have hD' : Measurable D' := shiftedPhysicalDistance_measurable hD
  have ha : 0<(2*Real.pi)⁻¹ := by positivity
  have hDp' : ∀ p∈A×ˢB,0<D' p := fun p hp=>mul_pos ha (hDpos p hp)
  have hDc' : ContinuousOn D' (A×ˢB) := continuousOn_const.mul hDcont
  have hfull : (μ.prod ν) (A×ˢB)ᶜ=0 := Measure.measure_prod_compl_eq_zero hμ hν
  have hnon : (A×ˢB).Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty.mp h,compl_empty,measure_univ] at hfull
    exact one_ne_zero hfull
  obtain ⟨p,hp,hmin⟩ := (hA.prod hB).exists_isMinOn hnon hDc'
  obtain ⟨q,hq,hmax⟩ := (hA.prod hB).exists_isMaxOn hnon hDc'
  let l := D' p
  let b := D' q
  have hl : 0<l := hDp' p hp
  let Γ := A×ˢB
  let w := fun p:E×E=>ENNReal.ofReal ((D' p)^(-nθ/2))
  let m := ((μ.prod ν).restrict Γ).withDensity w
  have hwm : Measurable w := (hD'.pow_const _).ennreal_ofReal
  have hbound : ∀ᵐ p ∂(μ.prod ν).restrict Γ,w p≤ENNReal.ofReal (l^(-nθ/2)) := by
    filter_upwards [ae_restrict_mem (hA.measurableSet.prod hB.measurableSet)] with x hx
    exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_nonpos hl (hmin hx) (by linarith))
  have hm : m ≤ ENNReal.ofReal (l^(-nθ/2)) • (μ.prod ν).restrict Γ := by
    rw [←withDensity_const]
    exact withDensity_mono hbound
  haveI : IsFiniteMeasure (ENNReal.ofReal (l^(-nθ/2)) • (μ.prod ν).restrict Γ) := by
    constructor
    rw [Measure.smul_apply,smul_eq_mul]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)
  haveI : IsFiniteMeasure m := isFiniteMeasure_of_le _ hm
  let α := m.map D'
  haveI : IsFiniteMeasure α := Measure.isFiniteMeasure_map _ _
  have hSupp : ∀ᵐ y ∂α,y∈Icc l b := by
    apply (ae_map_iff hD'.aemeasurable isClosed_Icc.measurableSet).2
    have hAE : ∀ᵐ x ∂m,x∈Γ :=
      (withDensity_absolutelyContinuous ((μ.prod ν).restrict Γ) w).ae_le
        (ae_restrict_mem (μ:=μ.prod ν) (hA.measurableSet.prod hB.measurableSet))
    exact hAE.mono (fun x hx=>⟨hmin hx,hmax hx⟩)
  exact actual_unshift_distance_AC (μ.prod ν) D hD
    (smoothPatch_prepared_mask_original_AC μ ν A B hA hB hμ hν D' hD' hDp' nθ G α rfl l b hSupp hMask)
end
end Falconer
