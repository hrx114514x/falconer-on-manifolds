import Falconer.ActualChargedClassLaw

open MeasureTheory Set
open scoped ENNReal BigOperators
namespace Falconer
noncomputable section

/-- Original disjoint class masses have total weight at most one,
not one unit of mass per class. -/
theorem charged_original_class_weights {X I : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] (hm : μ univ≤1)
    (s : Finset I) (C : I→Set X)
    (hC : ∀ i∈s,MeasurableSet (C i))
    (hdis : ∀ i∈s,∀ j∈s,i≠j→Disjoint (C i) (C j)) :
    ∑ i∈s,(μ (C i)).toReal≤1 := by
  have H := measure_biUnion_finset (μ:=μ) (s:=s) hdis hC
  have H' : ∑ i∈s,μ (C i)≤1 := H.symm ▸ (measure_mono (subset_univ _)).trans hm
  have H'' := ENNReal.toReal_mono (by simp : (1:ℝ≥0∞)≠⊤) H'
  rw [ENNReal.toReal_sum (fun i hi => measure_ne_top _ _)] at H''
  simpa using H''

/-- Exact Fourier transform of the original weighted class-pair
sum of original rectangle distance laws. -/
theorem charged_class_rectangle_measure_fourier
    {I J : Type*} (s : Finset I) (rect : I→Finset J)
    (w : I→ℝ) (hw : ∀ i∈s,0≤w i)
    (law : I→J→Measure ℝ) [∀ i j,IsFiniteMeasure (law i j)] (r : ℝ) :
    spatialMeasureFourier (∑ i∈s,ENNReal.ofReal (w i) • ∑ j∈rect i,law i j) r =
      ∑ i∈s,(w i:ℂ)*(∑ j∈rect i,spatialMeasureFourier (law i j) r) := by
  unfold spatialMeasureFourier
  have hi (i:I) : Integrable (fun x : ℝ=>spatialFourierChar x r) (∑ j∈rect i,law i j) :=
    integrable_finset_sum_measure.2 (fun j _ => integrable_spatialFourierChar (law i j) r)
  have hi' (i:I) : Integrable (fun x : ℝ=>spatialFourierChar x r)
      (ENNReal.ofReal (w i) • ∑ j∈rect i,law i j) :=
    (hi i).smul_measure ENNReal.ofReal_ne_top
  rw [integral_finset_sum_measure (fun i _ => hi' i)]
  apply Finset.sum_congr rfl
  intro i hi
  rw [integral_smul_measure,integral_finset_sum_measure
    (fun j _ => integrable_spatialFourierChar (law i j) r),ENNReal.toReal_ofReal (hw i hi)]
  rfl

/-- The exact original weighted class-pair and actual rectangle
shell estimate. Uniform per-rectangle energy (H) becomes at
most (K^2H), without any further class-cardinality loss. -/
theorem charged_class_rectangle_measure_shell
    {I J : Type*} (η : Measure ℝ) (s : Finset I) (rect : I→Finset J)
    (w : I→ℝ) (hw : ∀ i∈s,0≤w i) (hmass : ∑ i∈s,w i≤1)
    (law : I→J→Measure ℝ) [∀ i j,IsFiniteMeasure (law i j)]
    (K : ℕ) (H : ℝ≥0∞) (hK : ∀ i∈s,(rect i).card≤K)
    (hH : ∀ i∈s,∀ j∈rect i,(∫⁻ r,‖spatialMeasureFourier (law i j) r‖ₑ^2 ∂η)≤H) :
    (∫⁻ r,‖spatialMeasureFourier
      (∑ i∈s,ENNReal.ofReal (w i) • ∑ j∈rect i,law i j) r‖ₑ^2 ∂η)≤(K:ℝ≥0∞)^2*H := by
  simp_rw [charged_class_rectangle_measure_fourier s rect w hw law]
  exact charged_class_rectangle_shell_energy η s rect w hw hmass
    (fun i j=>spatialMeasureFourier (law i j))
    (fun i _ j _ => (smoothPatch_realMeasureFourier_continuous (law i j)).measurable)
    K H hK hH

end
end Falconer
