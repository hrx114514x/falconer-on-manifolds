import Falconer.FrostmanPatchNull
import Falconer.SmoothPatchTransverseOriginalAC
open Set MeasureTheory Metric
open scoped ENNReal NNReal
namespace Falconer
noncomputable section
set_option maxHeartbeats 2000000
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- A genuine original probability Frostman law has exponent at most
the actual Euclidean dimension, not an additional model hypothesis. -/
theorem FrostmanBound.le_finrank_of_probability
    (μ : Measure E) [IsProbabilityMeasure μ] {s : ℝ} (hs : 0<s) (hF : FrostmanBound μ s) :
    s≤Module.finrank ℝ E := by
  by_contra! h
  let t : ℝ≥0 := ⟨s,hs.le⟩
  have ht : (0:ℝ≥0)<t := by
    exact NNReal.coe_pos.mp hs
  have hdim : dimH (univ:Set E)<(t:ℝ≥0∞) := by
    rw [Real.dimH_univ_eq_finrank E]
    have h' : (Module.finrank ℝ E : ℝ≥0)<t := by
      apply NNReal.coe_lt_coe.mp
      simpa only [NNReal.coe_natCast] using h
    rw [←ENNReal.coe_natCast]
    exact ENNReal.coe_lt_coe.mpr h'
  have hnull := FrostmanBound.null_of_dimH_lt (s:=t) hF ht hdim
  rw [measure_univ] at hnull
  exact one_ne_zero hnull

/-- Use the same original law at any lower positive exponent; the large
radii cost at most its total finite mass, and small radii use monotonicity
of the real power. -/
theorem FrostmanBound.lower_positive_of_finite
    {μ : Measure E} [IsFiniteMeasure μ] {s t : ℝ}
    (hF : FrostmanBound μ s) (ht : 0<t) (hts : t≤s) : FrostmanBound μ t := by
  obtain ⟨C,hC,hball⟩ := hF
  let C' := max C (μ univ).toReal
  have hC' : 0≤C' := hC.trans (le_max_left _ _)
  refine ⟨C',hC',?_⟩
  intro x r hr
  by_cases h1 : r≤1
  · exact (hball x r hr).trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul (le_max_left _ _) (Real.rpow_le_rpow_of_exponent_ge hr h1 hts)
        (Real.rpow_nonneg hr.le _) hC'))
  · have hr1 : 1≤r := le_of_lt (lt_of_not_ge h1)
    have hpow : 1≤r^t := Real.one_le_rpow hr1 ht.le
    calc
      _ ≤ μ univ := measure_mono (subset_univ _)
      _ = ENNReal.ofReal (μ univ).toReal := (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
      _ ≤ ENNReal.ofReal (C'*r^t) := ENNReal.ofReal_le_ofReal <|
        (show (μ univ).toReal≤C' from le_max_right _ _).trans (by
          have h := mul_le_mul_of_nonneg_left hpow hC'
          rw [mul_one] at h
          exact h)

/-- The actual positive Frostman cap also holds at zero radius, since
the original law has no atoms. -/
theorem FrostmanBound.closedBall_nonneg
    {μ : Measure E} {s : ℝ} (hF : FrostmanBound μ s) (hs : 0<s) :
    ∃ C≥(0:ℝ),∀ x:E,∀ r≥(0:ℝ),μ (closedBall x r)≤ENNReal.ofReal (C*r^s) := by
  haveI := hF.noAtoms hs
  obtain ⟨C,hC,hball⟩ := hF
  refine ⟨C,hC,?_⟩
  intro x r hr
  rcases eq_or_lt_of_le hr with rfl|hr
  · simp [closedBall_zero,Real.zero_rpow hs.ne']
  · exact hball x r hr
end
end Falconer
