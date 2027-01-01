import Falconer.ActualRetainedSphereMask
import Falconer.ActualRejectedAxisJets
import Falconer.GnomonicFlatHessian

open Set Metric Filter
open scoped ContDiff InnerProductSpace Topology
namespace Falconer
noncomputable section
variable {E V : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

abbrev ActualGraphFrame (E V : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] := E × (V →L[ℝ] E)

def actualGraphFrameSet : Set (ActualGraphFrame E V) :=
  {p | ‖p.1‖=1 ∧ ∀ v:V, ⟪p.1,p.2 v⟫_ℝ=0 ∧ ‖p.2 v‖=‖v‖}

theorem actualGraphFrameSet_compact : IsCompact (actualGraphFrameSet : Set (ActualGraphFrame E V)) := by
  have hclosed : IsClosed (actualGraphFrameSet : Set (ActualGraphFrame E V)) := by
    have he : (actualGraphFrameSet : Set (ActualGraphFrame E V)) =
        {p | ‖p.1‖=1} ∩ (⋂ v:V, {p | ⟪p.1,p.2 v⟫_ℝ=0} ∩ {p | ‖p.2 v‖=‖v‖}) := by
      ext p
      simp [actualGraphFrameSet]
    rw [he]
    apply (isClosed_eq continuous_fst.norm continuous_const).inter
    apply isClosed_iInter
    intro v
    have h : Continuous (fun p : ActualGraphFrame E V => p.2 v) :=
      continuous_snd.clm_apply continuous_const
    exact (isClosed_eq (continuous_fst.inner h) continuous_const).inter
      (isClosed_eq h.norm continuous_const)
  apply (isCompact_closedBall (0:ActualGraphFrame E V) 1).of_isClosed_subset hclosed
  intro p hp
  rw [mem_closedBall,dist_zero_right,Prod.norm_def,max_le_iff]
  refine ⟨hp.1.le,ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun v => ?_)⟩
  rw [(hp.2 v).2,one_mul]

theorem actualGraphFrame_mem (q : E) (hq : ‖q‖=1) (T : V→ₗᵢ[ℝ] E)
    (hT : ∀ v, ⟪q,T v⟫_ℝ=0) : (q,T.toContinuousLinearMap)∈actualGraphFrameSet :=
  ⟨hq,fun v=>⟨hT v,T.norm_map v⟩⟩

def actualGraphFrameChart (p : ActualGraphFrame E V × V) : E :=
  (Real.sqrt (1+‖p.2‖^2))⁻¹ • (p.1.1+p.1.2 p.2)

theorem actualGraphFrameChart_contDiff :
    ContDiff ℝ ∞ (actualGraphFrameChart : ActualGraphFrame E V × V → E) := by
  have hq : ContDiff ℝ ∞ (fun p : ActualGraphFrame E V × V => 1+‖p.2‖^2) :=
    contDiff_const.add ((contDiff_norm_sq ℝ).comp contDiff_snd)
  have hh := (hq.sqrt (fun p => by positivity)).inv (fun p => (Real.sqrt_pos.2 (by positivity)).ne')
  exact hh.smul ((contDiff_fst.comp contDiff_fst).add
    ((contDiff_snd.comp contDiff_fst).clm_apply contDiff_snd))

theorem actualGraphFrameChart_unit (p : ActualGraphFrame E V × V)
    (hp : p.1∈actualGraphFrameSet) : ‖actualGraphFrameChart p‖=1 := by
  have h : ‖p.1.1+p.1.2 p.2‖^2=1+‖p.2‖^2 := by
    rw [norm_add_sq_real,hp.1,(hp.2 p.2).1,(hp.2 p.2).2]
    ring
  rw [actualGraphFrameChart,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  rw [←h,Real.sqrt_sq (norm_nonneg _)]
  exact inv_mul_cancel₀ (by
    intro H; rw [H] at h; nlinarith [sq_nonneg ‖p.2‖])

theorem actualGraphFrameChart_eq (q:E) (T:V→ₗᵢ[ℝ] E) (v:V) :
    actualGraphFrameChart ((q,T.toContinuousLinearMap),v)=gnomonicChart q T v := rfl

end
end Falconer
