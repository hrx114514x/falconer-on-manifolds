import Falconer.Geometry
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Measure.Typeclasses.NoAtoms

/-!
# Frostman input

The ball-growth inequality is an explicit hypothesis. These lemmas show that it
passes to restrictions and gives atomlessness for positive exponent; they do not
construct a Frostman measure from Hausdorff dimension on their own.
-/

open Filter Set MeasureTheory
open scoped ENNReal Topology

namespace Falconer

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]

def FrostmanBound (μ : Measure X) (s : ℝ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧
    ∀ (x : X) (r : ℝ), 0 < r →
      μ (Metric.closedBall x r) ≤ ENNReal.ofReal (C * r ^ s)

/-- Open-ball estimates suffice for the closed-ball convention used by
the Fourier and measure endpoints, with a single harmless constant. -/
theorem FrostmanBound.of_open_ball {μ : Measure X} {s C : ℝ} (hC : 0 ≤ C)
    (h : ∀ x : X, ∀ r : ℝ, 0 < r → μ (Metric.ball x r) ≤ ENNReal.ofReal (C * r ^ s)) :
    FrostmanBound μ s := by
  refine ⟨C * 2 ^ s, mul_nonneg hC (Real.rpow_nonneg (by norm_num) _), ?_⟩
  intro x r hr
  have hlt : r < 2*r := by linarith
  refine (measure_mono (Metric.closedBall_subset_ball hlt)).trans ?_
  convert h x (2*r) (by positivity) using 1
  rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) hr.le, mul_assoc]

theorem FrostmanBound.restrict {μ : Measure X} {s : ℝ} (h : FrostmanBound μ s) (E : Set X) :
    FrostmanBound (μ.restrict E) s := by
  obtain ⟨C, hC, hball⟩ := h
  exact ⟨C, hC, fun x r hr => (Measure.restrict_le_self _).trans (hball x r hr)⟩

theorem FrostmanBound.noAtoms {μ : Measure X} {s : ℝ} (h : FrostmanBound μ s)
    (hs : 0 < s) : NoAtoms μ := by
  obtain ⟨C, _, hball⟩ := h
  refine ⟨fun x => le_antisymm ?_ (zero_le _)⟩
  have hcont : Continuous (fun r : ℝ => ENNReal.ofReal (C * r ^ s)) :=
    ENNReal.continuous_ofReal.comp (continuous_const.mul (Real.continuous_rpow_const hs.le))
  have ht : Tendsto (fun r : ℝ => ENNReal.ofReal (C * r ^ s)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa [Real.zero_rpow (ne_of_gt hs)] using
      (hcont.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
  apply le_of_tendsto_of_tendsto tendsto_const_nhds ht
  filter_upwards [self_mem_nhdsWithin] with r hr
  have hr' : 0 < r := hr
  refine (measure_mono ?_).trans (hball x r hr')
  intro y hy
  simpa only [Set.mem_singleton_iff.mp hy, Metric.mem_closedBall, dist_self] using hr'.le

end Falconer
