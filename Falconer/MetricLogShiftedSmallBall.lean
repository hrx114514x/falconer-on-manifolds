import Falconer.MetricLogRayAssembly
import Falconer.CoordinateMetricCalibration
import Mathlib.Tactic

/-! Uniform shrinking of actual log/exp coordinate collars. A common
closed competitor ball is chosen first; then the smaller product ball
keeps every ray in it and makes the radius smaller than the exit cost. -/
open Set Metric Filter
open scoped ENNReal InnerProductSpace Topology
namespace Falconer
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E]

theorem metricLog_shifted_small_ball_margin
    (G : E → E →L[ℝ] E) (Exp Log : E × E → E) (o : E)
    {S T : Set (E × E)} (hS : IsOpen S) (hT : IsOpen T)
    (hS0 : (o,0) ∈ S) (hT0 : (o,o) ∈ T)
    (hExp : ContinuousOn Exp S) (hLog : ContinuousOn Log T)
    (hExp0 : Exp (o,0) = o) (hLog0 : Log (o,o) = 0)
    (hG : ContinuousAt G o)
    {R m : ℝ} (hR : 0 < R) (hm : 0 < m)
    (hTball : closedBall (o,o) R ⊆ T) :
    ∃ δ > 0, δ ≤ R/2 ∧
      ∀ x : E, x ∈ closedBall o δ → ∀ y : E, y ∈ closedBall o δ →
        (x,y) ∈ T ∧
        coordinateMetricSpeed (E := E) G x (Log (x,y)) ≤ m*(R-δ) ∧
        ∀ t : ℝ, |t| ≤ 1 →
          scaleSprayVelocity t (x,Log (x,y)) ∈ S ∧
          Exp (scaleSprayVelocity t (x,Log (x,y))) ∈ ball o R := by
  have he : ContinuousAt Exp ((o,0):E × E) :=
    hExp.continuousAt (hS.mem_nhds hS0)
  have hl : ContinuousAt Log ((o,o):E × E) :=
    hLog.continuousAt (hT.mem_nhds hT0)
  have hEB : ∀ᶠ p in 𝓝 ((o,0):E × E), p ∈ S ∧ Exp p ∈ ball o R :=
    (show ∀ᶠ p in 𝓝 ((o,0):E × E), p ∈ S from hS.mem_nhds hS0).and (he.eventually_mem (by change ball o R ∈ 𝓝 (Exp (o,0)); rw [hExp0]; exact ball_mem_nhds _ hR))
  obtain ⟨a,ha,ha'⟩ := Metric.mem_nhds_iff.mp hEB
  have hpair : ContinuousAt (fun p : E × E => (p.1,Log p)) ((o,o):E × E) :=
    continuous_fst.continuousAt.prodMk hl
  have hpair0 : (fun p : E × E => (p.1,Log p)) (o,o) = (o,0)  := by exact Prod.ext rfl hLog0
  have hh : ∀ᶠ p in 𝓝 ((o,o):E × E), (p.1,Log p) ∈ ball ((o,0):E × E) a :=
    hpair.eventually_mem (by change ball ((o,0):E × E) a ∈ 𝓝 (o, Log (o,o)); rw [hLog0]; exact ball_mem_nhds _ ha)
  have hspeed : ContinuousAt (fun p : E × E => coordinateMetricSpeed (E := E) G p.1 (Log p)) ((o,o):E × E) := by
    unfold coordinateMetricSpeed
    have hg : ContinuousAt (fun p : E × E => G p.1) (o,o) :=
      hG.comp (x := ((o,o):E × E)) continuous_fst.continuousAt
    have hApp : Continuous (fun p : (E →L[ℝ] E) × E => p.1 p.2) := continuous_fst.clm_apply continuous_snd
    exact (((hApp.continuousAt.comp (hg.prodMk hl)).inner hl)).sqrt
  have hspeed0 : coordinateMetricSpeed (E := E) G o (Log (o,o)) = 0 := by rw [hLog0]; simp [coordinateMetricSpeed]
  have hsmall : ∀ᶠ p in 𝓝 ((o,o):E × E), coordinateMetricSpeed (E := E) G p.1 (Log p) < m*(R/2) :=
    hspeed.eventually (gt_mem_nhds (by change coordinateMetricSpeed (E := E) G o (Log (o,o)) < _; rw [hspeed0]; exact mul_pos hm (half_pos hR)))
  obtain ⟨b,hb,hb'⟩ := Metric.mem_nhds_iff.mp (hh.and hsmall)
  let δ := min (b/2) (R/2)
  have hd : 0 < δ := lt_min (half_pos hb) (half_pos hR)
  have hdR : δ ≤ R/2 := min_le_right _ _
  have hdb : δ < b := (min_le_left _ _).trans_lt (half_lt_self hb)
  refine ⟨δ,hd,hdR,?_⟩
  intro x hx y hy
  have hp : (x,y) ∈ closedBall (o,o) δ := by
    rw [mem_closedBall,Prod.dist_eq,max_le_iff]
    exact ⟨mem_closedBall.mp hx,mem_closedBall.mp hy⟩
  have hpb : (x,y) ∈ ball ((o,o):E × E) b := by
    apply mem_ball.mpr
    exact (mem_closedBall.mp hp).trans_lt hdb
  have hpT : (x,y) ∈ T := hTball (closedBall_subset_closedBall (by linarith) hp)
  have hpairB := (hb' hpb).1
  have hrad := (hb' hpb).2
  refine ⟨hpT,hrad.le.trans (mul_le_mul_of_nonneg_left (by linarith) hm.le),?_⟩
  intro t ht
  exact ha' (metricLog_scale_ball o a (x,Log (x,y)) hpairB t ht)

end Falconer
