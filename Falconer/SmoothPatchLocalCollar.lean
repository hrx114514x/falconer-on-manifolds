import Falconer.MetricLogShared
import Falconer.SmoothPatchTwoPointUniform
import Falconer.SmoothPatchDirectionBorel

/-! A single actual diagonal collar supplies both orientations of the
angular directions, the transverse derivative kernel, and the uniform
antipodal cap implication. Shrinking occurs before choosing patches
or measures. -/
open Set Metric
open scoped ContDiff InnerProductSpace
namespace Falconer
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]

set_option maxHeartbeats 1400000 in
theorem exists_smoothPatch_local_collar
    {G : E → E →L[ℝ] E} {U : Set E} (hU : IsOpen U)
    (hG : ContDiffOn ℝ ∞ G U)
    (hp : ∀ x ∈ U, ∀ v ≠ 0, 0 < ⟪G x v,v⟫_ℝ)
    (hsym : ∀ x ∈ U, ∀ v w, ⟪G x v,w⟫_ℝ = ⟪G x w,v⟫_ℝ)
    (x₀ : E) (hx₀ : x₀ ∈ U) :
    ∃ δ > 0, ∃ C > 0, ∃ V : Set (E × E), ∃ Log : E × E → E,
      ∃ Ray : ℝ × (E × E) → E × E,
      IsOpen V ∧ closedBall (x₀,x₀) δ ⊆ V ∧
      Measurable (smoothPatchBorelDirection G Log V) ∧
      ContDiffOn ℝ ∞ (smoothPatchMetricDirection G Log) (V ∩ {p | p.1 ≠ p.2}) ∧
      (∀ x y : E, (x,y) ∈ V → x ≠ y →
        LinearMap.ker (fderiv ℝ (fun z => smoothPatchMetricDirection G Log (x,z)) y).toLinearMap =
          ℝ ∙ (Ray (1,(x,Log (x,y)))).2) ∧
      ∀ x ∈ closedBall x₀ δ, ∀ z ∈ closedBall x₀ δ, ∀ y ∈ closedBall x₀ δ,
        x ≠ z → y ≠ x → y ≠ z → ∀ r ≥ 0,
        ‖smoothPatchMetricDirection G Log (y,x) - smoothPatchMetricDirection G Log (y,z)‖ ≤ r →
        ‖smoothPatchMetricDirection G Log (x,z)-smoothPatchMetricDirection G Log (x,y)‖ ≤ C*r/dist x z ∨
        ‖smoothPatchMetricDirection G Log (x,z)-(-smoothPatchMetricDirection G Log (x,y))‖ ≤ C*r/dist x z := by
  obtain ⟨S,T,hS,hT,hS0,hT0,Exp,Log,Ray,hE,hL,hRay,hr,hl,hzero,hscale,hF,
    hρ,hnon,hρ0,hGauss,hcost⟩ := exists_metricLog_radius_flow_collar hU hG hp hsym x₀ hx₀
  obtain ⟨T₀,hT₀,hT₀0,hT₀T,hrev⟩ :=
    metricLog_radius_flow_reverse hU hG hp x₀ S T hS hT hS0 hT0 Exp Log Ray hL hRay hr hl hzero hscale hF
  obtain ⟨a,ha,C,hC,hcap⟩ := smoothPatch_actual_uniform_twoPoint hU hG hp hsym
    Exp Log Ray x₀ hx₀ hS hT hS0 hT0 hE hL hRay hzero hr hl hscale hF
  obtain ⟨b,hb,hbS⟩ := Metric.isOpen_iff.mp hS (x₀,0) hS0
  obtain ⟨c,hc,hcT₀⟩ := Metric.isOpen_iff.mp hT₀ (x₀,x₀) hT₀0
  obtain ⟨d,hd,hdU⟩ := Metric.isOpen_iff.mp hU x₀ hx₀
  let e := min b (min c d)
  have he : 0 < e := lt_min hb (lt_min hc hd)
  let V := ball (x₀,x₀) e
  have hV : IsOpen V := isOpen_ball
  have hVT₀ : V ⊆ T₀ := (ball_subset_ball ((min_le_right _ _).trans (min_le_left _ _))).trans hcT₀
  have hVT : V ⊆ T := hVT₀.trans hT₀T
  have hbase : MapsTo Prod.fst V U := by
    intro p h
    apply hdU
    have hh := mem_ball.mp h
    rw [Prod.dist_eq,max_lt_iff] at hh
    exact mem_ball.mpr (hh.1.trans_le ((min_le_right _ _).trans (min_le_right _ _)))
  have hz : ∀ p ∈ V, Exp (p.1,0) = p.1 := by
    intro p h
    apply hzero
    apply hbS
    have hh := mem_ball.mp h
    rw [Prod.dist_eq,max_lt_iff] at hh
    rw [mem_ball,Prod.dist_eq,max_lt_iff,dist_self]
    exact ⟨hh.1.trans_le (min_le_left _ _),hb⟩
  have hm := smoothPatchBorelDirection_measurable hV hG (hL.mono hVT) hbase hp
    (fun p h => (hr p (hVT h)).2) hz
  have hsm := (smoothPatch_metricDirection_smooth_offdiag hV hG (hL.mono hVT) hbase hp
    (fun p h => (hr p (hVT h)).2) hz).2
  let δ := min a (e/2)
  have hδ : 0 < δ := lt_min ha (half_pos he)
  have hδV : closedBall (x₀,x₀) δ ⊆ V :=
    closedBall_subset_ball ((min_le_right _ _).trans_lt (half_lt_self he))
  refine ⟨δ,hδ,C,hC,V,Log,Ray,hV,hδV,hm,hsm,?_,?_⟩
  · intro x y hxy hne
    have ht := hVT hxy
    have hnonzero := smoothPatch_log_nonzero_offdiag x y hne (hr _ ht).2 (hz _ hxy)
    have hpos : 0 < coordinateMetricSpeed G x (Log (x,y)) :=
      Real.sqrt_pos.2 (hp x (hbase hxy) _ hnonzero)
    obtain ⟨hD,hunit⟩ := hGauss x y ht hpos.ne'
    have hrad := (hrev (x,y) (hVT₀ hxy)).2.2.2.2
    exact smoothPatch_metricDirection_kernel hS hT hE hL hr x y (Ray (1,(x,Log (x,y)))).2
      ht hpos.ne' hD hunit hrad
  · intro x hx z hz' y hy hne hey hez r hr' hdir
    exact hcap x (closedBall_subset_closedBall (min_le_left _ _) hx)
      z (closedBall_subset_closedBall (min_le_left _ _) hz')
      y (closedBall_subset_closedBall (min_le_left _ _) hy) hne hey hez r hr' hdir
end Falconer
