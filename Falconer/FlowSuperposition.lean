/-
Adapted for real scalars and Lean 4.19 from lc-analysis, ODE/Flow.lean,
commit f27dd1c228cc3990ce9faccdc754c50a53146922.
Copyright (c) 2026 glaroton. All rights reserved.
Apache License 2.0: see third_party/lc-analysis-LICENSE.
-/
import Falconer.FlowSuperpositionBase
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ContDiff.Operations

open Set Metric Filter
open scoped Topology ContDiff
namespace Falconer

universe u
variable {T : Type*} [TopologicalSpace T] [CompactSpace T]
variable {E F : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The derivative of pointwise superposition in the sup norm. -/
theorem hasFDerivAt_flowSuperpose {f : E → F} {U : Set E}
    (hU : IsOpen U) (hf : ContDiffOn ℝ 1 f U)
    {γ : C(T,E)} (hγ : γ ∈ flowMapsInto U) :
    HasFDerivAt (flowSuperpose f) (flowPointwiseApply (T := T) (E := E) (F := F) (flowSuperpose (fderiv ℝ f) γ)) γ := by
  have hDc : ContinuousOn (fderiv ℝ f) U := hf.continuousOn_fderiv_of_isOpen hU le_rfl
  have hDf (x : E) (hx : x ∈ U) : HasFDerivAt f (fderiv ℝ f x) x :=
    ((hf.differentiableOn le_rfl).differentiableAt (hU.mem_nhds hx)).hasFDerivAt
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro c hc
  obtain ⟨δ,hδ,htube⟩ := flow_path_tube hU hDc hγ hc
  filter_upwards [ball_mem_nhds (0 : C(T,E)) hδ] with η hη
  have hη' (t : T) : ‖η t‖ < δ :=
    (ContinuousMap.norm_coe_le_norm η t).trans_lt (mem_ball_zero_iff.1 hη)
  have hγη : γ + η ∈ flowMapsInto U := fun t ↦
    (htube t _ (by simpa [dist_eq_norm] using hη' t)).1
  refine (ContinuousMap.norm_le _ (mul_nonneg hc.le (norm_nonneg _))).2 fun t ↦ ?_
  simp only [ContinuousMap.sub_apply, flowPointwiseApply_apply,
    flowSuperpose_apply hf.continuousOn hγη, flowSuperpose_apply hf.continuousOn hγ,
    flowSuperpose_apply hDc hγ, ContinuousMap.add_apply]
  have hM := (convex_ball (γ t) δ).norm_image_sub_le_of_norm_hasFDerivWithin_le'
    (f := f) (f' := fderiv ℝ f) (φ := fderiv ℝ f (γ t)) (C := c) (y := γ t + η t)
    (fun x hx ↦ (hDf x (htube t x hx).1).hasFDerivWithinAt)
    (fun x hx ↦ by simpa [dist_eq_norm] using (htube t x hx).2.le)
    (mem_ball_self hδ) (by change dist (γ t + η t) (γ t) < δ; rw [dist_eq_norm,add_sub_cancel_left]; exact hη' t)
  simp only [add_sub_cancel_left] at hM
  exact hM.trans (mul_le_mul_of_nonneg_left (ContinuousMap.norm_coe_le_norm η t) hc.le)

/-- The order induction also applies to operator-valued functions. -/
theorem contDiffOn_flowSuperpose_nat {U : Set E} (hU : IsOpen U) (n : ℕ) :
    ∀ {F : Type u} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F},
      ContDiffOn ℝ n f U →
        ContDiffOn ℝ n (flowSuperpose (T := T) f) (flowMapsInto (T := T) U) := by
  induction n with
  | zero =>
    intro F _ _ f hf
    rw [Nat.cast_zero, contDiffOn_zero] at hf ⊢
    exact continuousOn_flowSuperpose hU hf
  | succ n ih =>
    intro F _ _ f hf
    have hf1 : ContDiffOn ℝ 1 f U := hf.of_le (by exact_mod_cast Nat.le_add_left 1 n)
    have hD : ContDiffOn ℝ n (fderiv ℝ f) U := hf.fderiv_of_isOpen hU (by simp)
    rw [Nat.cast_succ, contDiffOn_succ_iff_fderiv_of_isOpen (isOpen_flowMapsInto hU)]
    refine ⟨fun γ hγ ↦ (hasFDerivAt_flowSuperpose hU hf1 hγ).differentiableAt.differentiableWithinAt,
      by simp, ?_⟩
    have hOp : ContDiff ℝ n (flowPointwiseApply (T := T) (E := E) (F := F)) :=
      ContinuousLinearMap.contDiff _
    exact (hOp.comp_contDiffOn (ih hD)).congr
      (fun γ hγ ↦ (hasFDerivAt_flowSuperpose hU hf1 hγ).fderiv)

theorem contDiffOn_flowSuperpose_infty {U : Set E} (hU : IsOpen U) {f : E → F}
    (hf : ContDiffOn ℝ ∞ f U) :
    ContDiffOn ℝ ∞ (flowSuperpose (T := T) f) (flowMapsInto (T := T) U) := by
  rw [contDiffOn_infty] at hf ⊢
  exact fun n ↦ contDiffOn_flowSuperpose_nat hU n (hf n)

end Falconer
