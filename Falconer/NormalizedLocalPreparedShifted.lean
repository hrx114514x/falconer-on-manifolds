import Falconer.NormalizedLocalPreparedShell
import Falconer.ActualShiftedPhysicalMaskScale
open Set MeasureTheory
open scoped ENNReal
namespace Falconer
theorem normalized_local_prepared_positive_original_shifted
    {E : Type*} [MetricSpace E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    (μ ν : Measure E) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (D : E×E→ℝ) (hD : Measurable D) (rel : Set (E×E)) (hrel : MeasurableSet rel)
    (h : NormalizedLocalPreparedShell μ ν (shiftedPhysicalDistance D) rel) :
    ∃ Γ⊆rel,MeasurableSet Γ ∧ 0<(μ.prod ν) Γ ∧ ((μ.prod ν).restrict Γ).map D≪volume := by
  obtain ⟨Γ,hΓs,hΓ,hΓpos,hΓac⟩ := normalized_local_prepared_positive_original μ ν
    (shiftedPhysicalDistance D) (shiftedPhysicalDistance_measurable hD) rel hrel h
  exact ⟨Γ,hΓs,hΓ,hΓpos,actual_unshift_distance_AC ((μ.prod ν).restrict Γ) D hD hΓac⟩
end Falconer
