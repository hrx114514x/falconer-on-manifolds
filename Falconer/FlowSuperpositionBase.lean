/-
Adapted from lc-analysis at f27dd1c, LocallyConvexAnalysis/ODE/Flow.lean.
Copyright (c) 2026 glaroton. All rights reserved.
Apache License 2.0: see third_party/lc-analysis-LICENSE.
-/
import Falconer.FlowCompactTube
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.Analysis.NormedSpace.OperatorNorm.Bilinear
import Mathlib.Tactic

open Set Metric
namespace Falconer

variable {T E F : Type*} [TopologicalSpace T] [CompactSpace T]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]

def flowMapsInto (U : Set E) : Set C(T,E) := {p | ∀ t, p t ∈ U}

open Classical in
noncomputable def flowSuperpose (f : E → F) (p : C(T,E)) : C(T,F) :=
  if h : Continuous (f ∘ p) then ⟨f ∘ p,h⟩ else 0

omit [CompactSpace T] [NormedSpace ℝ E] [NormedSpace ℝ F] in
theorem flowSuperpose_apply {U : Set E} {f : E → F} (hf : ContinuousOn f U)
    {p : C(T,E)} (hp : p ∈ flowMapsInto U) (t : T) : flowSuperpose f p t = f (p t) := by
  have hc : Continuous (f ∘ p) := hf.comp_continuous p.continuous hp
  simp [flowSuperpose,hc]

omit [NormedSpace ℝ E] in
theorem flow_path_tube {G : Type*} [PseudoMetricSpace G] {U : Set E} {f : E → G}
    (hU : IsOpen U) (hf : ContinuousOn f U) {p : C(T,E)} (hp : p ∈ flowMapsInto U)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ t, ∀ y, dist y (p t) < δ → y ∈ U ∧ dist (f y) (f (p t)) < ε := by
  obtain ⟨δ,hδ,h⟩ := exists_forall_dist_lt_of_isCompact (isCompact_range p.continuous)
    hU (range_subset_iff.mpr hp) hf hε
  exact ⟨δ,hδ,fun t y hy ↦ h _ (mem_range_self t) y hy⟩

omit [NormedSpace ℝ E] in
theorem isOpen_flowMapsInto {U : Set E} (hU : IsOpen U) :
    IsOpen (flowMapsInto (T := T) U) := by
  refine Metric.isOpen_iff.mpr fun p hp ↦ ?_
  obtain ⟨δ,hδ,H⟩ := flow_path_tube hU continuousOn_id hp one_pos
  exact ⟨δ,hδ,fun p' hp' t ↦
    (H t _ ((ContinuousMap.dist_apply_le_dist (f := p') (g := p) t).trans_lt (mem_ball.1 hp'))).1⟩

omit [NormedSpace ℝ E] [NormedSpace ℝ F] in
theorem continuousOn_flowSuperpose {U : Set E} {f : E → F} (hU : IsOpen U)
    (hf : ContinuousOn f U) : ContinuousOn (flowSuperpose (T := T) f) (flowMapsInto U) := by
  refine Metric.continuousOn_iff.mpr fun p hp ε he ↦ ?_
  obtain ⟨δ,hδ,H⟩ := flow_path_tube hU hf hp (half_pos he)
  refine ⟨δ,hδ,fun p' hp' hd ↦ ((ContinuousMap.dist_le (half_pos he).le).mpr
    (fun t ↦ ?_)).trans_lt (half_lt_self he)⟩
  rw [flowSuperpose_apply hf hp', flowSuperpose_apply hf hp]
  exact (H t _ ((ContinuousMap.dist_apply_le_dist (f := p') (g := p) t).trans_lt hd)).2.le

/-- Pointwise application of a continuous path of operators. -/
noncomputable def flowPointwiseApply :
    C(T,E →L[ℝ] F) →L[ℝ] C(T,E) →L[ℝ] C(T,F) :=
  LinearMap.mkContinuous₂
    (LinearMap.mk₂ ℝ (fun (A : C(T,E →L[ℝ] F)) (p : C(T,E)) ↦
      (⟨fun t ↦ A t (p t), A.continuous.clm_apply p.continuous⟩ : C(T,F)))
      (fun _ _ _ ↦ by ext; simp) (fun _ _ _ ↦ by ext; simp)
      (fun _ _ _ ↦ by ext; simp) (fun _ _ _ ↦ by ext; simp))
    1 fun A p ↦ by
      rw [one_mul]
      refine (ContinuousMap.norm_le _ (by positivity)).mpr fun t ↦ ?_
      exact ((A t).le_opNorm (p t)).trans
        (mul_le_mul (A.norm_coe_le_norm t) (p.norm_coe_le_norm t) (norm_nonneg _) (norm_nonneg A))

@[simp]
theorem flowPointwiseApply_apply (A : C(T,E →L[ℝ] F)) (p : C(T,E)) (t : T) :
    flowPointwiseApply (T := T) (E := E) (F := F) A p t = A t (p t) := rfl

end Falconer
