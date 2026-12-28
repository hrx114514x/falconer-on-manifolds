import Mathlib.Topology.MetricSpace.HausdorffDimension
import Mathlib.Tactic.Linarith

/-!
# Metric preliminaries for Falconer distance sets

These lemmas work with the specified metric itself, not distances measured in its
coordinates. The chart lemma transfers the dimension of the **source** set, not
its distances. No Riemannian or Finsler chart existence theorem is asserted.
-/

open Set Filter TopologicalSpace
open scoped ENNReal NNReal Topology

namespace Falconer

/-- The set of all distances between a point of `S` and a point of `T`. -/
def distanceImage {X : Type*} [PseudoMetricSpace X] (S T : Set X) : Set ℝ :=
  (fun p : X × X => dist p.1 p.2) '' (S ×ˢ T)

@[simp]
theorem mem_distanceImage {X : Type*} [PseudoMetricSpace X] {S T : Set X} {r : ℝ} :
    r ∈ distanceImage S T ↔ ∃ x ∈ S, ∃ y ∈ T, dist x y = r := by
  constructor
  · rintro ⟨⟨x, y⟩, ⟨hx, hy⟩, h⟩
    exact ⟨x, hx, y, hy, h⟩
  · rintro ⟨x, hx, y, hy, h⟩
    exact ⟨(x, y), ⟨hx, hy⟩, h⟩

theorem distanceImage_mono {X : Type*} [PseudoMetricSpace X]
    {S S' T T' : Set X} (hS : S ⊆ S') (hT : T ⊆ T') :
    distanceImage S T ⊆ distanceImage S' T' :=
  Set.image_mono fun _ h => ⟨hS h.1, hT h.2⟩

theorem distanceImage_isCompact {X : Type*} [PseudoMetricSpace X] {S T : Set X}
    (hS : IsCompact S) (hT : IsCompact T) : IsCompact (distanceImage S T) :=
  (hS.prod hT).image (continuous_fst.dist continuous_snd)

theorem distanceImage_measurableSet {X : Type*} [PseudoMetricSpace X] {S T : Set X}
    (hS : IsCompact S) (hT : IsCompact T) : MeasurableSet (distanceImage S T) :=
  (distanceImage_isCompact hS hT).isClosed.measurableSet

/-- The upper bound in the critical-dimension conclusion is automatic. -/
theorem dimH_distanceImage_le_one {X : Type*} [MetricSpace X] (S T : Set X) :
    dimH (distanceImage S T) ≤ 1 :=
  (dimH_mono (subset_univ _)).trans_eq Real.dimH_univ

/-- A chart and its Lipschitz inverse preserve Hausdorff dimension on the chart domain. -/
theorem dimH_image_eq_of_chart {X Y : Type*} [EMetricSpace X] [EMetricSpace Y]
    {S : Set X} {f : X → Y} {g : Y → X} {K L : ℝ≥0}
    (hf : LipschitzOnWith K f S) (hg : LipschitzOnWith L g (f '' S))
    (hinv : Set.LeftInvOn g f S) : dimH (f '' S) = dimH S := by
  have himage : g '' (f '' S) = S := by
    ext x
    constructor
    · rintro ⟨_, ⟨z, hz, rfl⟩, h⟩
      rwa [← h, hinv hz]
    · intro hx
      exact ⟨f x, ⟨x, hx, rfl⟩, hinv hx⟩
  have hdim := hg.dimH_image_le
  rw [himage] at hdim
  exact le_antisymm hf.dimH_image_le hdim

/-- Coordinate changes preserving the metric exactly also preserve the distance
image. Merely bi-Lipschitz changes are insufficient for this conclusion. -/
theorem distanceImage_image_eq_of_isometry {X Y : Type*}
    [PseudoMetricSpace X] [PseudoMetricSpace Y] {f : X → Y}
    (hf : Isometry f) (S T : Set X) :
    distanceImage (f '' S) (f '' T) = distanceImage S T := by
  ext r
  simp only [mem_distanceImage]
  constructor
  · rintro ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, hr⟩
    exact ⟨x, hx, y, hy, (hf.dist_eq x y).symm.trans hr⟩
  · rintro ⟨x, hx, y, hy, hr⟩
    exact ⟨f x, ⟨x, hx, rfl⟩, f y, ⟨y, hy, rfl⟩, (hf.dist_eq x y).trans hr⟩

/-- Quantitative separation of two small closed balls around distinct endpoints. -/
theorem half_dist_le_dist_of_mem_closedBalls {X : Type*} [PseudoMetricSpace X]
    {x y a b : X} (ha : a ∈ Metric.closedBall x (dist x y / 4))
    (hb : b ∈ Metric.closedBall y (dist x y / 4)) :
    dist x y / 2 ≤ dist a b := by
  have ha' : dist x a ≤ dist x y / 4 := by
    rw [dist_comm x a]
    exact Metric.mem_closedBall.mp ha
  have hb' : dist b y ≤ dist x y / 4 := Metric.mem_closedBall.mp hb
  have htri := dist_triangle4 x a b y
  linarith

/-- Cover the off-diagonal part of `S × T` by countably many separated
rectangles. When `S` and `T` are compact, each side of every rectangle is compact.
The centers remain in the off-diagonal product. -/
theorem countable_offDiagonal_rectangles {X : Type*} [MetricSpace X]
    [SecondCountableTopology X] (S T : Set X) :
    ∃ C : Set (X × X), C.Countable ∧
      C ⊆ {p ∈ S ×ˢ T | p.1 ≠ p.2} ∧
      {p ∈ S ×ˢ T | p.1 ≠ p.2} =
        ⋃ p ∈ C, (S ∩ Metric.closedBall p.1 (dist p.1 p.2 / 4)) ×ˢ
          (T ∩ Metric.closedBall p.2 (dist p.1 p.2 / 4)) := by
  let D : Set (X × X) := {p ∈ S ×ˢ T | p.1 ≠ p.2}
  let R : X × X → Set (X × X) := fun p =>
    (S ∩ Metric.closedBall p.1 (dist p.1 p.2 / 4)) ×ˢ
      (T ∩ Metric.closedBall p.2 (dist p.1 p.2 / 4))
  have hR (p : X × X) (hp : p ∈ D) : R p ∈ 𝓝[D] p := by
    have hpos : 0 < dist p.1 p.2 / 4 := div_pos (dist_pos.mpr hp.2) (by norm_num)
    have hrect : Metric.closedBall p.1 (dist p.1 p.2 / 4) ×ˢ
        Metric.closedBall p.2 (dist p.1 p.2 / 4) ∈ 𝓝 p :=
      prod_mem_nhds (Metric.closedBall_mem_nhds p.1 hpos) (Metric.closedBall_mem_nhds p.2 hpos)
    exact Filter.mem_of_superset
      (inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds hrect))
      (fun _ h => ⟨⟨h.1.1.1, h.2.1⟩, ⟨h.1.1.2, h.2.2⟩⟩)
  obtain ⟨C, hCD, hC, hcover⟩ := countable_cover_nhdsWithin hR
  refine ⟨C, hC, hCD, le_antisymm hcover ?_⟩
  change (⋃ p ∈ C, R p) ⊆ D
  refine iUnion₂_subset fun p hp q hq => ⟨⟨hq.1.1, hq.2.1⟩, ?_⟩
  have hd : 0 < dist p.1 p.2 := dist_pos.mpr (hCD hp).2
  have hgap := half_dist_le_dist_of_mem_closedBalls hq.1.2 hq.2.2
  exact dist_pos.mp ((half_pos hd).trans_le hgap)

/-- One point of a compact set sees the original strict dimension threshold at every
positive radius; intersections with its closed balls remain compact. -/
theorem exists_compact_local_dimension {X : Type*} [MetricSpace X] [SecondCountableTopology X]
    {S : Set X} {s : ℝ≥0∞} (hS : IsCompact S) (hs : s < dimH S) :
    ∃ x ∈ S, ∀ ⦃ρ : ℝ⦄, 0 < ρ →
      IsCompact (S ∩ Metric.closedBall x ρ) ∧ s < dimH (S ∩ Metric.closedBall x ρ) := by
  obtain ⟨x, hx, hlocal⟩ := exists_mem_nhdsWithin_lt_dimH_of_lt_dimH hs
  refine ⟨x, hx, ?_⟩
  intro ρ hρ
  refine ⟨hS.inter_right Metric.isClosed_closedBall, hlocal _ ?_⟩
  exact inter_mem self_mem_nhdsWithin
    (mem_nhdsWithin_of_mem_nhds (Metric.closedBall_mem_nhds x hρ))

/-- A countable cover of a set above a strict dimension threshold has a piece
above that threshold. No claim that one piece attains the supremum is needed. -/
theorem exists_inter_dimH_gt_of_countable_cover {ι X : Type*} [Countable ι] [EMetricSpace X]
    {S : Set X} {U : ι → Set X} {s : ℝ≥0∞} (hcover : S ⊆ ⋃ i, U i)
    (hs : s < dimH S) : ∃ i, s < dimH (S ∩ U i) := by
  by_contra! h
  have hsub : S ⊆ ⋃ i, (S ∩ U i) := by
    intro x hx
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hcover hx)
    exact Set.mem_iUnion.mpr ⟨i, hx, hi⟩
  apply (not_le_of_gt hs)
  calc
    dimH S ≤ dimH (⋃ i, (S ∩ U i)) := dimH_mono hsub
    _ = ⨆ i, dimH (S ∩ U i) := dimH_iUnion _
    _ ≤ s := iSup_le h

end Falconer
