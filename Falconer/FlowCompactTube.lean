/-
Copyright (c) 2026 glaroton. All rights reserved.
Apache License 2.0: see third_party/lc-analysis-LICENSE.
Ported from lc-analysis at f27dd1c, LocallyConvexAnalysis/ODE/Flow.lean.
-/
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Topology.ContinuousOn

open Set Metric
namespace Falconer

/-- Uniform continuity on an open tube around a compact range. -/
theorem exists_forall_dist_lt_of_isCompact {X Y : Type*} [PseudoMetricSpace X]
    [PseudoMetricSpace Y] {K U : Set X} (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U)
    {g : X → Y} (hg : ContinuousOn g U) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ x ∈ K, ∀ y, dist y x < δ → y ∈ U ∧ dist (g y) (g x) < ε := by
  let c : X → Set X := fun p => U ∩ g ⁻¹' ball (g p) (ε / 2)
  have hc : ∀ p, IsOpen (c p) := fun p => hg.isOpen_inter_preimage hU isOpen_ball
  have hcov : K ⊆ ⋃ p, c p := fun x hx =>
    mem_iUnion.2 ⟨x, hKU hx, mem_ball_self (half_pos hε)⟩
  obtain ⟨δ, hδ, H⟩ := lebesgue_number_lemma_of_metric hK hc hcov
  refine ⟨δ, hδ, fun x hx y hy => ?_⟩
  obtain ⟨p, hp⟩ := H x hx
  have hy' := hp (mem_ball.2 hy)
  have hx' := hp (mem_ball_self hδ)
  refine ⟨hy'.1, ?_⟩
  calc dist (g y) (g x) ≤ dist (g y) (g p) + dist (g x) (g p) := dist_triangle_right _ _ _
    _ < ε / 2 + ε / 2 := add_lt_add hy'.2 hx'.2
    _ = ε := add_halves ε
end Falconer
