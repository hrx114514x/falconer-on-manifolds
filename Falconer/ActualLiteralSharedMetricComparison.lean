import Falconer.SmoothPatchIntrinsicChargedAffinePhaseRay
import Falconer.SmoothPatchLogBounds
import Falconer.IntrinsicCollarConstruction
open Set Metric MeasureTheory Filter
open scoped ContDiff Topology
namespace Falconer
noncomputable section
variable {E:Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [CompleteSpace E]

/-- The exact shared spray gives true two-sided metric comparison
on a smaller fixed compact ball, before choosing the normalized A
test family or any original Frostman law. No second distance or
phase is introduced. -/
theorem actualLiteral_shared_metric_comparison
    {G:E→E→L[ℝ] E} {U:Set E} {Exp Log:E×E→E} {S T:Set (E×E)}
    {Ray:ℝ×(E×E)→E×E} {δ:ℝ} {D:E×E→ℝ}
    (hδ:0<δ) (hCert:ActualSharedSprayCertificate G U Exp Log S T Ray δ D)
    (hS:IsOpen S) (hT:IsOpen T) (hExp:ContDiffOn ℝ ∞ Exp S) (hLog:ContDiffOn ℝ ∞ Log T)
    (hRight:∀ p∈T,(p.1,Log p)∈S∧Exp (p.1,Log p)=p.2)
    (hLeft:∀ p∈S,(p.1,Exp p)∈T∧Log (p.1,Exp p)=p.2)
    (hG:ContinuousOn G U) (hp:∀ x∈U,∀ v≠0,0<@inner ℝ E _ (G x v) v) :
    ∃ r>0,∃ m>0,∃ M>0,closedBall (0:E) r⊆U∧
      (∀ x∈closedBall (0:E) r,∀ y∈closedBall (0:E) r,
        m*dist x y≤D (x,y)∧D (x,y)≤M*dist x y) ∧
      (∀ x∈closedBall (0:E) r,D (x,x)=0)∧
      (∀ x∈closedBall (0:E) r,∀ y∈closedBall (0:E) r,D (x,y)=D (y,x)) := by
  obtain ⟨ε,hε,A,hA,B,hB,hSS,hTT,hE,hL⟩:=smoothPatch_local_exp_log_lipschitz Exp Log hS hT hExp hLog (0:E) hCert.exp_zero_mem hCert.log_zero_mem
  have hLog0:Log ((0:E),0)=0:=by
    have hh:Log (0,Exp (0,0))=0:=(hLeft _ hCert.exp_zero_mem).2
    rwa [hCert.exp_zero _ hCert.exp_zero_mem] at hh
  have hcont:ContinuousAt Log ((0:E),0):=hLog.continuousOn.continuousAt (hT.mem_nhds hCert.log_zero_mem)
  have hevent:∀ᶠ p in 𝓝 ((0:E),0), Log p∈ball (0:E) ε :=
    hcont.eventually_mem (by rw [hLog0];exact ball_mem_nhds 0 hε)
  obtain ⟨r₀,hr₀,hsmall⟩:=Metric.mem_nhds_iff.mp hevent
  let r:=min (r₀/2) (min ε (δ/2))
  have hr:0<r:=lt_min (half_pos hr₀) (lt_min hε (half_pos hδ))
  have hrε:r≤ε:=(min_le_right _ _).trans (min_le_left _ _)
  have hrδ:r≤δ/2:=(min_le_right _ _).trans (min_le_right _ _)
  have hU:closedBall (0:E) r⊆U:=(closedBall_subset_ball (hrδ.trans_lt (half_lt_self hδ))).trans hCert.ball_U
  obtain ⟨a,ha,b,hb,H⟩:=coordinateMetricSpeed_bounds_of_compact_positive (isCompact_closedBall (0:E) r)
    (hG.mono hU) (fun x hx v hv=>hp x (hU hx) v hv)
  let m:=a/A
  let M:=b*B
  have hpair (x:E) (hx:x∈closedBall (0:E) r) (y:E) (hy:y∈closedBall (0:E) r) :
      (x,y)∈ball (0:E×E) δ := by
    rw [mem_ball,Prod.dist_eq,max_lt_iff]
    exact ⟨(mem_closedBall.mp hx).trans_lt (hrδ.trans_lt (half_lt_self hδ)),
      (mem_closedBall.mp hy).trans_lt (hrδ.trans_lt (half_lt_self hδ))⟩
  have hS0 (x:E) (hx:x∈closedBall (0:E) r) : (x,(0:E))∈S:=by
    apply hSS
    rw [mem_closedBall,Prod.dist_eq,max_le_iff,dist_self]
    exact ⟨(mem_closedBall.mp hx).trans hrε,hε.le⟩
  have hdiag (x:E) (hx:x∈closedBall (0:E) r):Log (x,x)=0:=by
    have hh:Log (x,Exp (x,0))=0:=(hLeft _ (hS0 x hx)).2
    rwa [hCert.exp_zero x (hS0 x hx)] at hh
  refine ⟨r,hr,m,div_pos ha hA,M,mul_pos hb hB,hU,?_,?_,?_⟩
  · intro x hx y hy
    have hxε: x∈closedBall (0:E) ε:=closedBall_subset_closedBall hrε hx
    have hyε: y∈closedBall (0:E) ε:=closedBall_subset_closedBall hrε hy
    have hxy:(y,x)∈T:=by
      apply hTT
      rw [mem_closedBall,Prod.dist_eq,max_le_iff]
      exact ⟨mem_closedBall.mp hyε,mem_closedBall.mp hxε⟩
    have hyxLog:Log (y,x)∈closedBall (0:E) ε:=by
      apply ball_subset_closedBall
      apply hsmall
      rw [mem_ball,Prod.dist_eq,max_lt_iff]
      exact ⟨(mem_closedBall.mp hy).trans_lt ((min_le_left _ _).trans_lt (half_lt_self hr₀)),
        (mem_closedBall.mp hx).trans_lt ((min_le_left _ _).trans_lt (half_lt_self hr₀))⟩
    have hlo:=hE y hyε (Log (y,x)) hyxLog 0 (mem_closedBall_self hε.le)
    rw [(hRight (y,x) hxy).2,hCert.exp_zero y (hS0 y hy),dist_zero_right] at hlo
    have hup:=hL y hyε x hxε y hyε
    rw [hdiag y hy,dist_zero_right] at hup
    have hD:=hCert.actual_dist (x,y) (hpair x hx y hy)
    rw [hD]
    refine ⟨?_,(H y hy (Log (y,x))).2.trans ?_⟩
    · have hh: (dist x y)/A≤‖Log (y,x)‖:=(div_le_iff₀ hA).mpr (by simpa [mul_comm] using hlo)
      refine (show m*dist x y=a*(dist x y/A) by dsimp [m];ring).le.trans ?_
      exact (mul_le_mul_of_nonneg_left hh ha.le).trans (H y hy (Log (y,x))).1
    · simpa [M,mul_assoc,dist_comm] using mul_le_mul_of_nonneg_left hup hb.le
  · intro x hx
    rw [hCert.actual_dist (x,x) (hpair x hx x hx),hdiag x hx]
    simp [coordinateMetricSpeed]
  · intro x hx y hy
    exact hCert.symmetric (x,y) (hpair x hx y hy)
end
end Falconer
