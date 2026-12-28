import Falconer.Geometry
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.Order.IntermediateValue

/-!
# An unconditional positive-length case

For a set containing two distinct points in one preconnected subset, a single
pinned distance image contains a nondegenerate interval. Unlike the local-to-global
reductions, this result has no hypothesis about any unproved analytic estimate.
-/

open Set MeasureTheory
open scoped ENNReal

namespace Falconer

variable {X : Type*} [MetricSpace X]

theorem pinned_distance_contains_interval {S : Set X} (hS : IsPreconnected S)
    {x y : X} (hx : x ∈ S) (hy : y ∈ S) :
    Set.Icc 0 (dist x y) ⊆ (fun z : X => dist x z) '' S := by
  have hc := hS.image (fun z : X => dist x z)
    (continuous_const.dist continuous_id).continuousOn
  apply hc.Icc_subset
  · exact ⟨x, hx, dist_self x⟩
  · exact ⟨y, hy, rfl⟩

theorem volume_distanceImage_pos_of_preconnected_subset
    {S E : Set X} (hS : IsPreconnected S) (hSE : S ⊆ E)
    {x y : X} (hx : x ∈ S) (hy : y ∈ S) (hxy : x ≠ y) :
    0 < volume (distanceImage E E) := by
  have hsub : Set.Icc 0 (dist x y) ⊆ distanceImage E E := by
    intro r hr
    obtain ⟨z, hz, hdist⟩ := pinned_distance_contains_interval hS hx hy hr
    exact mem_distanceImage.mpr ⟨x, hSE hx, z, hSE hz, hdist⟩
  have hpos : 0 < volume (Set.Icc 0 (dist x y)) := by
    rw [Real.volume_Icc, sub_zero, ENNReal.ofReal_pos]
    exact dist_pos.mpr hxy
  exact hpos.trans_le (measure_mono hsub)

end Falconer
