import Falconer.Geometry
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric
import Mathlib.MeasureTheory.Measure.AbsolutelyContinuous
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.WithDensity

/-!
# Measure-theoretic endpoints of the Falconer argument

These lemmas isolate two deductions in `riem/main.md`: gluing local absolute
continuity across countably many patches and deducing positive measure of a
distance image from an absolutely continuous pushforward of positive mass.
They do not establish the geometric or analytic absolute-continuity hypothesis.
-/

open Set MeasureTheory
open scoped ENNReal

namespace Falconer

/-- A positive-mass relation whose image lies in `t` and whose restricted
pushforward is absolutely continuous forces `t` to have positive measure.
Measurability of `t` and of the restricting set `s` is not needed. -/
theorem measure_pos_of_restrict_map_absolutelyContinuous
    {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] {f : X → Y}
    {μ : Measure X} {ν : Measure Y} {s : Set X} {t : Set Y}
    (hf : Measurable f) (hs : s ⊆ f ⁻¹' t) (hμ : 0 < μ s)
    (hac : (μ.restrict s).map f ≪ ν) :
    0 < ν t := by
  by_contra h
  have ht : ν t = 0 := nonpos_iff_eq_zero.mp (le_of_not_gt h)
  have hp := Measure.le_map_apply (μ := μ.restrict s) hf.aemeasurable t
  rw [Measure.restrict_apply_superset hs, hac ht] at hp
  exact (not_le_of_gt hμ) hp

/-- Absolute continuity of a pushforward can be checked on countably many
restrictions whose union covers the source up to a null set. The patches need
not be disjoint or measurable. -/
theorem map_absolutelyContinuous_of_countable_cover
    {X Y I : Type*} [MeasurableSpace X] [MeasurableSpace Y] [Countable I]
    {μ : Measure X} {ν : Measure Y} {f : X → Y} (hf : Measurable f)
    (s : I → Set X) (hcover : μ ((⋃ i, s i)ᶜ) = 0)
    (hac : ∀ i, (μ.restrict (s i)).map f ≪ ν) :
    μ.map f ≪ ν := by
  refine Measure.AbsolutelyContinuous.mk ?_
  intro t ht ht_null
  rw [Measure.map_apply hf ht]
  have hp : ∀ i, μ ((f ⁻¹' t) ∩ s i) = 0 := by
    intro i
    have hi : (μ.restrict (s i)).map f t = 0 := hac i ht_null
    rwa [Measure.map_apply hf ht, Measure.restrict_apply (hf ht)] at hi
  have hn : μ (⋃ i, (f ⁻¹' t) ∩ s i) = 0 := measure_iUnion_null hp
  refine measure_mono_null ?_ (measure_union_null hn hcover)
  intro x hx
  by_cases h : x ∈ ⋃ i, s i
  · obtain ⟨i, hi⟩ := mem_iUnion.mp h
    exact Or.inl (mem_iUnion.mpr ⟨i, hx, hi⟩)
  · exact Or.inr h

/-- A pointwise open-patch estimate on a full-measure set suffices:
second countability supplies the countable family needed for gluing. -/
theorem map_absolutelyContinuous_of_local_open
    {X Y : Type*} [TopologicalSpace X] [SecondCountableTopology X]
    [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} {f : X → Y} (hf : Measurable f)
    (Z : Set X) (hZ : μ Zᶜ = 0)
    (hlocal : ∀ x ∈ Z, ∃ s : Set X, x ∈ s ∧ IsOpen s ∧ (μ.restrict s).map f ≪ ν) :
    μ.map f ≪ ν := by
  let P : Set (Set X) := {s | IsOpen s ∧ (μ.restrict s).map f ≪ ν}
  obtain ⟨T, hT, hUT⟩ := TopologicalSpace.isOpen_iUnion_countable
    (fun s : P => s.val) (fun s => s.property.1)
  letI : Countable T := hT.to_subtype
  refine map_absolutelyContinuous_of_countable_cover hf (fun s : T => s.val.val) ?_
    (fun s => s.val.property.2)
  rw [iUnion_subtype, hUT]
  refine measure_mono_null (compl_subset_compl.mpr ?_) hZ
  intro x hx
  obtain ⟨s, hxs, hOpen, hac⟩ := hlocal x hx
  exact mem_iUnion.mpr ⟨⟨s, hOpen, hac⟩, hxs⟩

/-- It also suffices to establish absolute continuity on relations with
arbitrarily small exceptional mass, as in the diffuse case of the manuscript. -/
theorem map_absolutelyContinuous_of_arbitrarily_small_exception
    {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} {f : X → Y} (hf : Measurable f)
    (hgood : ∀ ε : ℝ≥0∞, 0 < ε →
      ∃ s : Set X, μ sᶜ < ε ∧ (μ.restrict s).map f ≪ ν) :
    μ.map f ≪ ν := by
  refine Measure.AbsolutelyContinuous.mk ?_
  intro t ht ht_null
  rw [Measure.map_apply hf ht]
  by_contra h
  obtain ⟨s, hs, hac⟩ := hgood _ (bot_lt_iff_ne_bot.mpr h)
  have hi : (μ.restrict s).map f t = 0 := hac ht_null
  rw [Measure.map_apply hf ht, Measure.restrict_apply (hf ht)] at hi
  have hbound : μ (f ⁻¹' t) ≤ μ sᶜ := calc
    μ (f ⁻¹' t) ≤ μ ((f ⁻¹' t) ∩ s) + μ ((f ⁻¹' t) \ s) :=
      measure_le_inter_add_diff _ _ _
    _ = μ ((f ⁻¹' t) \ s) := by rw [hi, zero_add]
    _ ≤ μ sᶜ := measure_mono (fun _ hx => hx.2)
  exact (not_lt_of_ge hbound) hs

/-- Passing from an absolutely continuous full pushforward to the
pushforward of any restricted relation preserves absolute continuity. -/
theorem restrict_map_absolutelyContinuous
    {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] {f : X → Y}
    {μ : Measure X} {ν : Measure Y} (hf : Measurable f) (s : Set X)
    (hac : μ.map f ≪ ν) :
    (μ.restrict s).map f ≪ ν :=
  (Measure.absolutelyContinuous_of_le (Measure.map_mono Measure.restrict_le_self hf)).trans hac

/-- Removing a positive weight preserves absolute continuity of the
pushforward. Positivity is required only almost everywhere for the source
measure, which can already be restricted to a separated relation. -/
theorem map_absolutelyContinuous_of_positive_weight
    {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} {f : X → Y} {w : X → ℝ≥0∞}
    (hf : Measurable f) (hw : AEMeasurable w μ)
    (hwpos : ∀ᵐ x ∂μ, w x ≠ 0) (hac : (μ.withDensity w).map f ≪ ν) :
    μ.map f ≪ ν :=
  ((withDensity_absolutelyContinuous' hw hwpos).map hf).trans hac

/-- The diagonal is product-null when the second source measure is atomless. -/
theorem prod_diagonal_null_of_noAtoms
    {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [SecondCountableTopology X] (μ ν : Measure X) [NoAtoms ν] :
    (μ.prod ν) (diagonal X) = 0 := by
  refine Measure.measure_prod_null_of_ae_null isClosed_diagonal.measurableSet ?_
  filter_upwards [] with x
  have h : Prod.mk x ⁻¹' diagonal X = {x} := by
    ext y
    simp [diagonal, eq_comm]
  simp [h]

/-- One-set specialization of the intrinsic two-set distance image. -/
abbrev metricDistanceSet {X : Type*} [PseudoMetricSpace X] (E : Set X) : Set ℝ :=
  distanceImage E E

/-- A compact set determines a compact set of distances. -/
theorem isCompact_metricDistanceSet
    {X : Type*} [PseudoMetricSpace X] {E : Set X} (hE : IsCompact E) :
    IsCompact (metricDistanceSet E) :=
  distanceImage_isCompact hE hE

/-- Positive-length conclusion for any positive product-measure relation
inside the pair set, conditional on absolute continuity of its distance
pushforward. -/
theorem volume_metricDistanceSet_pos_of_relation
    {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [SecondCountableTopology X]
    {E : Set X} {R : Set (X × X)} {μ ν : Measure X}
    (hR : R ⊆ E ×ˢ E) (hμ : 0 < (μ.prod ν) R)
    (hac : ((μ.prod ν).restrict R).map (fun p : X × X => dist p.1 p.2) ≪ volume) :
    0 < volume (metricDistanceSet E) := by
  refine measure_pos_of_restrict_map_absolutelyContinuous measurable_dist ?_ hμ hac
  exact fun p hp => ⟨p, hR hp, rfl⟩

/-- The compact-source positivity deduction, assuming positive mass of the
compact set in both source measures and absolute continuity of the
full distance pushforward. The conclusion does not assert the analytic
absolute-continuity estimate. -/
theorem volume_metricDistanceSet_pos_of_compact_source
    {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [SecondCountableTopology X]
    {E : Set X} {μ ν : Measure X} [SFinite ν]
    (hE : IsCompact E) (hμ : 0 < μ E) (hν : 0 < ν E)
    (hac : (μ.prod ν).map (fun p : X × X => dist p.1 p.2) ≪ volume) :
    MeasurableSet (metricDistanceSet E) ∧ 0 < volume (metricDistanceSet E) := by
  refine ⟨(isCompact_metricDistanceSet hE).measurableSet, ?_⟩
  refine volume_metricDistanceSet_pos_of_relation (μ := μ) (ν := ν) (R := E ×ˢ E) Subset.rfl ?_ ?_
  · rw [Measure.prod_prod]
    exact ENNReal.mul_pos_iff.mpr ⟨hμ, hν⟩
  · exact restrict_map_absolutelyContinuous measurable_dist _ hac

/-- On a metric space an atomless pair measure can be handled by a
countable family of off-diagonal patches. Combined with the analytic
absolute-continuity estimates on the patches this yields positive length
for the distance set of a compact positive-mass source. -/
theorem volume_metricDistanceSet_pos_of_offDiagonal_cover
    {X I : Type*} [Countable I] [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [SecondCountableTopology X]
    {E : Set X} {μ ν : Measure X} [SFinite ν] [NoAtoms ν]
    (hE : IsCompact E) (hμ : 0 < μ E) (hν : 0 < ν E)
    (s : I → Set (X × X)) (hcover : (diagonal X)ᶜ ⊆ ⋃ i, s i)
    (hac : ∀ i, ((μ.prod ν).restrict (s i)).map (fun p : X × X => dist p.1 p.2) ≪
      volume) :
    MeasurableSet (metricDistanceSet E) ∧ 0 < volume (metricDistanceSet E) := by
  refine volume_metricDistanceSet_pos_of_compact_source hE hμ hν ?_
  refine map_absolutelyContinuous_of_countable_cover measurable_dist s ?_ hac
  apply measure_mono_null _ (prod_diagonal_null_of_noAtoms μ ν)
  simpa only [compl_compl] using compl_subset_compl.mpr hcover

/-- A version of the compact-source deduction with a local hypothesis
at each unequal pair, rather than a separately supplied countable cover. -/
theorem volume_metricDistanceSet_pos_of_local_offDiagonal
    {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [SecondCountableTopology X]
    {E : Set X} {μ ν : Measure X} [SFinite ν] [NoAtoms ν]
    (hE : IsCompact E) (hμ : 0 < μ E) (hν : 0 < ν E)
    (hlocal : ∀ p : X × X, p.1 ≠ p.2 →
      ∃ s : Set (X × X), p ∈ s ∧ IsOpen s ∧
        ((μ.prod ν).restrict s).map (fun q : X × X => dist q.1 q.2) ≪ volume) :
    MeasurableSet (metricDistanceSet E) ∧ 0 < volume (metricDistanceSet E) := by
  refine volume_metricDistanceSet_pos_of_compact_source hE hμ hν ?_
  refine map_absolutelyContinuous_of_local_open measurable_dist (diagonal X)ᶜ ?_ ?_
  · simpa only [compl_compl] using prod_diagonal_null_of_noAtoms μ ν
  · exact hlocal

end Falconer
