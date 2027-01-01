import Falconer.CoordinatePhaseInfimum

/-! Uniform normalized-coordinate metric speed bounds and the small
exit margin required to certify a phase gap. -/
open Set Metric Filter
open scoped InnerProductSpace Topology
namespace Falconer

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem coordinateMetricSpeed_bounds_of_close_id (G : E → E →L[ℝ] E)
    {x : E} (h : ‖G x - ContinuousLinearMap.id ℝ E‖ ≤ (1/2:ℝ)) (v : E) :
    (1/2:ℝ) * ‖v‖ ≤ coordinateMetricSpeed G x v ∧
      coordinateMetricSpeed G x v ≤ 2*‖v‖ := by
  let A := G x - ContinuousLinearMap.id ℝ E
  have hn := norm_nonneg v
  have hh : ‖A v‖ ≤ (1/2:ℝ)*‖v‖ := (A.le_opNorm v).trans
    (mul_le_mul_of_nonneg_right h hn)
  have hb := (abs_real_inner_le_norm (A v) v).trans (mul_le_mul_of_nonneg_right hh hn)
  have he : ⟪A v,v⟫_ℝ = ⟪G x v,v⟫_ℝ - ‖v‖^2 := by
    simp only [A,ContinuousLinearMap.sub_apply,ContinuousLinearMap.id_apply,
      inner_sub_left,real_inner_self_eq_norm_sq]
  rw [he] at hb
  have hb' := abs_le.mp hb
  unfold coordinateMetricSpeed
  constructor
  · apply (Real.le_sqrt (by positivity) (by nlinarith [hb'.1])).2
    nlinarith [hb'.1]
  · apply (Real.sqrt_le_left (by positivity)).2
    nlinarith [hb'.2]

theorem exists_normalized_metric_speed_collar {G : E → E →L[ℝ] E} {U : Set E}
    (hU : IsOpen U) (h0 : (0:E) ∈ U) (hG : ContinuousOn G U)
    (hG0 : G 0 = ContinuousLinearMap.id ℝ E) :
    ∃ R > (0:ℝ), closedBall (0:E) R ⊆ U ∧
      ∀ x ∈ closedBall (0:E) R, ∀ v : E,
        (1/2:ℝ)*‖v‖ ≤ coordinateMetricSpeed G x v ∧ coordinateMetricSpeed G x v ≤ 2*‖v‖ := by
  have hGc : ContinuousAt (fun x ↦ G x - ContinuousLinearMap.id ℝ E) (0:E) :=
    (hG.continuousAt (hU.mem_nhds h0)).sub continuousAt_const
  have hnear : ∀ᶠ x in nhds (0:E), ‖G x - ContinuousLinearMap.id ℝ E‖ < (1/2:ℝ) := by
    apply hGc.norm.eventually_lt continuousAt_const
    simp [hG0]
  obtain ⟨r,hr,hr'⟩ := Metric.mem_nhds_iff.mp
    ((show ∀ᶠ x in nhds (0:E), x ∈ U from hU.mem_nhds h0).and hnear)
  refine ⟨r/2,half_pos hr,?_,?_⟩
  · intro x hx
    exact (hr' (mem_ball.mpr ((mem_closedBall.mp hx).trans_lt (half_lt_self hr)))).1
  · intro x hx v
    exact coordinateMetricSpeed_bounds_of_close_id G
      (hr' (mem_ball.mpr ((mem_closedBall.mp hx).trans_lt (half_lt_self hr)))).2.le v

theorem metricPhase_gap_le_exit_margin
    {D : Set E} {G : E → E →L[ℝ] E} {T : E → E} {φ : E → ℝ} {R r : ℝ}
    (hD : Convex ℝ D) (hφ : ∀ x ∈ D, HasFDerivAt φ (innerSL ℝ (G x (T x))) x)
    (hp : ∀ x ∈ D, ∀ v ≠ 0, 0 < ⟪G x v,v⟫_ℝ)
    (hs : ∀ x ∈ D, ∀ v w, ⟪G x v,w⟫_ℝ = ⟪G x w,v⟫_ℝ)
    (hunit : ∀ x ∈ D, ⟪G x (T x),T x⟫_ℝ = 1)
    (hupper : ∀ x ∈ D, ∀ v, coordinateMetricSpeed G x v ≤ 2*‖v‖)
    {x y : E} (hx : x ∈ D) (hy : y ∈ D) (hxn : ‖x‖ ≤ r) (hyn : ‖y‖ ≤ r)
    (hr : 9*r ≤ R) :
    |φ y - φ x| ≤ (1/2:ℝ)*(R-r) := by
  have hd := coordinateMetricPhase_increment_le_euclidean hD (by norm_num) hφ hp hs hunit hupper hx hy
  have hxy := norm_sub_le y x
  linarith

end Falconer
