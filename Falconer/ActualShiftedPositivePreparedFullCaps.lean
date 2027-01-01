import Falconer.ActualPositivePreparedFullWeightedMask
import Falconer.IntrinsicChargedLocalShellShifted
import Falconer.ActualShiftedPhysicalMaskScale
import Falconer.SmoothPatchTwoDirectionSpectralData
open Set Metric MeasureTheory Filter
open scoped ENNReal
namespace Falconer
noncomputable section
/-- Full original local product cap readiness (in the very same A
angular parameter at both pins) feeds the common prepared-mask
shell input and gives a positive prepared relation without any plate
filter. This is the analytic even-dimension interface. -/
theorem actual_shifted_positive_prepared_of_full_caps
    {E : Type} [MetricSpace E] [Zero E] [MeasurableSpace E] [BorelSpace E]
    (μ ν : Measure E) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (A B : Set E) (hA : IsCompact A) (hB : IsCompact B) (hdis : Disjoint A B)
    (hμ : μ Aᶜ=0) (hν : ν Bᶜ=0)
    (rel : Set (E×E)) (hrel : 0<(μ.prod ν) rel)
    (D : E×E→ℝ) (hD : Measurable D) (hDcont : ContinuousOn D (A×ˢB))
    (hDpos : ∀ p∈A×ˢB,0<D p)
    (w : E→E→E) (r s S σ : ℝ) (hAr : A⊆ball (0:E) r) (hBr : B⊆ball (0:E) r)
    (hFμ : FrostmanBound μ s) (hFν : FrostmanBound ν s) (hσ : 0<σ) (nθ : ℕ)
    (hAvail : radialAvailable (μ.prod ν) (radialOriginalPinTest μ ν w (fun y x=>w x y)) (A×ˢB) S)
    (hShell : IntrinsicChargedLocalShellShifted D w r s S σ nθ) :
    ActualPositivePreparedShell (μ.prod ν) (shiftedPhysicalDistance D) rel := by
  obtain ⟨l,b,hl,hlb,e,he,C,hC,Gs,α,hαf,β,hβf,hα,hαpos,hSupp,hData⟩ :=
    smoothPatch_two_direction_spectral_data μ ν A B hA hB hμ hν D hD hDcont hDpos
      w (fun y x=>w x y) S σ nθ hσ (by positivity) hAvail
  letI : IsFiniteMeasure α := hαf
  letI : ∀ N,IsFiniteMeasure (β N) := hβf
  have hMask := hShell μ ν A B hA hB hdis hAr hBr hDcont hDpos hμ hν hFμ hFν
    Gs (fun N=>⟨(hData N).1,(hData N).2.1,(hData N).2.2.1⟩) α β hα
    (fun N=>(hData N).2.2.2.1) ⟨C,e,hC,he,fun N=>(hData N).2.2.2.2⟩
  have hfull : (μ.prod ν) (A×ˢB)ᶜ=0 := Measure.measure_prod_compl_eq_zero hμ hν
  have hEq : (μ.prod ν).restrict (A×ˢB)=μ.prod ν :=
    Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr hfull)
  rw [hEq] at hMask
  have hnon : (A×ˢB).Nonempty := by
    by_contra hn
    rw [Set.not_nonempty_iff_eq_empty.mp hn,compl_empty,measure_univ] at hfull
    exact one_ne_zero hfull
  let D' := shiftedPhysicalDistance D
  have hD' : Measurable D' := shiftedPhysicalDistance_measurable hD
  have hDcont' : ContinuousOn D' (A×ˢB) := continuousOn_const.mul hDcont
  have hDpos' : ∀ p∈A×ˢB,0<D' p := fun p hp=>mul_pos (by positivity) (hDpos p hp)
  obtain ⟨p,hp,hmin⟩ := (hA.prod hB).exists_isMinOn hnon hDcont'
  obtain ⟨q,hq,hmax⟩ := (hA.prod hB).exists_isMaxOn hnon hDcont'
  exact actual_positive_prepared_of_full_weighted_mask (μ.prod ν) (A×ˢB) rel
    (hA.measurableSet.prod hB.measurableSet) hfull hrel D' hD' nθ (hDpos' p hp) (hmax hp)
    ((ae_iff.mpr hfull).mono (fun x hx=>⟨hmin hx,hmax hx⟩)) Gs
    (fun N=>(hData N).2.1) hMask
end
end Falconer
