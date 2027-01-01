import Falconer.Geometry
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Compact localization without a loss of Hausdorff dimension

For a compact source of positive dimension, finitely many local patches suffice.
One compact patch has the *exact* dimension of the source. This is stronger than
strict-threshold localization and lets a local critical-dimension theorem transfer
to the global compact-set statement. It does not prove the local theorem itself.
-/

open Set MeasureTheory
open scoped ENNReal

namespace Falconer

variable {X : Type*} [MetricSpace X]

/-- Shrinking to some compact closed-ball piece preserves the full dimension. -/
theorem exists_compact_ball_piece_dimH_eq {E : Set X}
    (hE : IsCompact E) (hdim : 0 < dimH E)
    (ρ : X → ℝ) (hρ : ∀ x, 0 < ρ x) :
    ∃ x ∈ E, IsCompact (E ∩ Metric.closedBall x (ρ x)) ∧
      dimH (E ∩ Metric.closedBall x (ρ x)) = dimH E := by
  classical
  have hcover : E ⊆ ⋃ x ∈ E, Metric.ball x (ρ x) := by
    intro y hy
    exact mem_iUnion.mpr ⟨y, mem_iUnion.mpr ⟨hy, Metric.mem_ball_self (hρ y)⟩⟩
  obtain ⟨F, hFE, hFfinite, hFc⟩ :=
    hE.elim_finite_subcover_image (fun x _ => Metric.isOpen_ball (x := x) (ε := ρ x)) hcover
  let P : X → Set X := fun x => E ∩ Metric.closedBall x (ρ x)
  have hsub : E ⊆ ⋃ x ∈ F, P x := by
    intro y hy
    obtain ⟨x, hx⟩ := mem_iUnion.mp (hFc hy)
    obtain ⟨hxF, hball⟩ := mem_iUnion.mp hx
    exact mem_iUnion.mpr ⟨x, mem_iUnion.mpr ⟨hxF, hy, Metric.ball_subset_closedBall hball⟩⟩
  have hdim_le : dimH E ≤ ⨆ x ∈ F, dimH (P x) := by
    calc
      dimH E ≤ dimH (⋃ x ∈ F, P x) := dimH_mono hsub
      _ = ⨆ x ∈ F, dimH (P x) := dimH_bUnion hFfinite.countable P
  have hFne : hFfinite.toFinset.Nonempty := by
    obtain ⟨y, hy⟩ : E.Nonempty := by
      by_contra hn
      rw [Set.not_nonempty_iff_eq_empty.mp hn, dimH_empty] at hdim
      exact (lt_irrefl _ hdim)
    obtain ⟨x, hx⟩ := mem_iUnion.mp (hFc hy)
    obtain ⟨hxF, _⟩ := mem_iUnion.mp hx
    exact ⟨x, hFfinite.mem_toFinset.mpr hxF⟩
  obtain ⟨x, hx, hmax⟩ := hFfinite.toFinset.exists_max_image (fun x => dimH (P x)) hFne
  refine ⟨x, hFE (hFfinite.mem_toFinset.mp hx), hE.inter_right Metric.isClosed_closedBall, ?_⟩
  refine le_antisymm (dimH_mono inter_subset_left) (hdim_le.trans ?_)
  exact iSup_le fun y => iSup_le fun hy => hmax y (hFfinite.mem_toFinset.mpr hy)

/-- The supercritical local positive-length assertion, if available, implies
positive length for an arbitrary compact source above the same threshold. -/
theorem distanceImage_volume_pos_of_local
    {a : ℝ≥0∞} {E : Set X} (hE : IsCompact E) (ha : a < dimH E)
    (hlocal : ∀ x : X, ∃ ρ : ℝ, 0 < ρ ∧
      ∀ K : Set X, IsCompact K → K ⊆ Metric.closedBall x ρ →
        a < dimH K → 0 < volume (distanceImage K K)) :
    0 < volume (distanceImage E E) := by
  choose ρ hρ hK using hlocal
  obtain ⟨x, _, hcompact, heq⟩ :=
    exists_compact_ball_piece_dimH_eq hE ((zero_le a).trans_lt ha) ρ hρ
  have hpos := hK x _ hcompact inter_subset_right (heq ▸ ha)
  exact hpos.trans_le (measure_mono (distanceImage_mono inter_subset_left inter_subset_left))

/-- Transfer a local Hausdorff-dimension lower bound to any compact source of the
same positive dimension. No continuity of the bound at the threshold is needed. -/
theorem distanceImage_dimH_lower_of_local
    {a b : ℝ≥0∞} {E : Set X} (hE : IsCompact E) (ha : 0 < a) (hEa : dimH E = a)
    (hlocal : ∀ x : X, ∃ ρ : ℝ, 0 < ρ ∧
      ∀ K : Set X, IsCompact K → K ⊆ Metric.closedBall x ρ →
        dimH K = a → b ≤ dimH (distanceImage K K)) :
    b ≤ dimH (distanceImage E E) := by
  choose ρ hρ hK using hlocal
  have hd : 0 < dimH E := hEa ▸ ha
  obtain ⟨x, _, hcompact, heq⟩ := exists_compact_ball_piece_dimH_eq hE hd ρ hρ
  exact (hK x _ hcompact inter_subset_right (heq.trans hEa)).trans
    (dimH_mono (distanceImage_mono inter_subset_left inter_subset_left))

end Falconer
