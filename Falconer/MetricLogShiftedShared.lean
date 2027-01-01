import Falconer.MetricLogShared
import Falconer.MetricLogShiftedSmallBall
import Falconer.MetricShiftedRadialIntrinsic
open Set Metric Filter MeasureTheory ChartedSpace
open scoped Manifold InnerProductSpace ContDiff Topology
namespace Falconer
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]

variable {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ,E) 1 M]

set_option maxHeartbeats 1800000 in
theorem exists_metricLog_shifted_intrinsic_shared
    {G : E → E →L[ℝ] E} {U : Set E} {Q : M → E → ℝ} (z : M) (o : E)
    {scale : ℝ} (hs : 0 < scale) (hU : IsOpen U) (h0 : o ∈ U)
    (hchart : U ⊆ (chartAt E z).target)
    (hG : ContDiffOn ℝ ∞ G U)
    (hp : ∀ x ∈ U, ∀ v ≠ 0, 0 < ⟪G x v,v⟫_ℝ)
    (hsy : ∀ x ∈ U, ∀ v w, ⟪G x v,w⟫_ℝ = ⟪G x w,v⟫_ℝ)
    (hpull : ∀ u ∈ U, ∀ v : E,
      ⟪G u v,v⟫_ℝ = scale^2 * Q ((chartAt E z).symm u)
        (mfderivWithin 𝓘(ℝ,E) 𝓘(ℝ,E) (extChartAt 𝓘(ℝ,E) z).symm
          (range (𝓘(ℝ,E))) u v)) :
    ∃ δ > 0, ∃ S T T₀ : Set (E × E), ∃ Exp Log : E × E → E,
      ∃ Ray : ℝ × (E × E) → E × E,
      IsOpen S ∧ IsOpen T ∧ IsOpen T₀ ∧ (o,0) ∈ S ∧ (o,o) ∈ T₀ ∧
      closedBall (o,o) δ ⊆ T₀ ∧ T₀ ⊆ T ∧
      ContDiffOn ℝ ∞ Exp S ∧ ContDiffOn ℝ ∞ Log T ∧
      ContDiffOn ℝ ∞ Ray (Ioo (-2:ℝ) 2 ×ˢ S) ∧
      (∀ p ∈ T, (p.1,Log p) ∈ S ∧ Exp (p.1,Log p) = p.2) ∧
      (∀ z ∈ S, (z.1,Exp z) ∈ T ∧ Log (z.1,Exp z) = z.2) ∧
      (∀ x, (x,0) ∈ S → Exp (x,0) = x) ∧
      (∀ z ∈ S, ∀ t, |t| ≤ 1 → (Ray (t,z)).1 = Exp (scaleSprayVelocity t z)) ∧
      (∀ z ∈ S, Ray (0,z) = z ∧
        ∀ t ∈ Ioo (-2:ℝ) 2, (Ray (t,z)).1 ∈ U ∧
          HasDerivAt (fun s => (Ray (s,z)).1) (Ray (t,z)).2 t ∧
          HasDerivAt (fun s => (Ray (s,z)).2)
            (-metricSprayCoefficient G (Ray (t,z)).1 (Ray (t,z)).2 (Ray (t,z)).2) t) ∧
      (∀ p ∈ T₀,
        let z := (p.1,Log p)
        let w := (Ray (1,z)).2
        (Ray (1,z)).1 = p.2 ∧
        (∀ t : ℝ, |t| ≤ 1 → (p.1,(Ray (t,z)).1) ∈ T ∧
          Log (p.1,(Ray (t,z)).1) = t • Log p) ∧
        (p.2,p.1) ∈ T ∧ Log (p.2,p.1) = -w ∧
        fderiv ℝ (fun y : E => Log (p.1,y)) p.2 w = Log p) ∧
      (∀ x y, (x,y) ∈ T → coordinateMetricSpeed G x (Log (x,y)) ≠ 0 →
        HasFDerivAt (fun z => coordinateMetricSpeed G x (Log (x,z)))
          (innerSL ℝ (G y ((coordinateMetricSpeed G x (Log (x,y)))⁻¹ •
             (Ray (1,(x,Log (x,y)))).2))) y ∧
        ⟪G y ((coordinateMetricSpeed G x (Log (x,y)))⁻¹ • (Ray (1,(x,Log (x,y)))).2),
          ((coordinateMetricSpeed G x (Log (x,y)))⁻¹ • (Ray (1,(x,Log (x,y)))).2)⟫_ℝ = 1) ∧
      ∀ x y : E, x ∈ closedBall o δ → y ∈ closedBall o δ →
        sInf ((fun P : IntrinsicPiecewisePath Q ((chartAt E z).symm x)
          ((chartAt E z).symm y) => scale * P.length) '' univ) =
          coordinateMetricSpeed G x (Log (x,y)) := by
  obtain ⟨S,T,hS,hT,hS0,hT0,Exp,Log,Ray,hExp,hLog,hSmoothRay,hRight,hLeft,hzero,hscale,hFlow,
    hφ,hφn,_,hder,hRay⟩ := exists_metricLog_radius_flow_collar hU hG hp hsy o h0
  obtain ⟨T₀,hT₀,hT₀0,hT₀T,hRev⟩ := metricLog_radius_flow_reverse hU hG hp o
    S T hS hT hS0 hT0 Exp Log Ray hLog hSmoothRay hRight hLeft hzero hscale hFlow
  obtain ⟨a,ha,ha'⟩ := Metric.isOpen_iff.mp hT₀ (o,o) hT₀0
  obtain ⟨b,hb,hb'⟩ := Metric.isOpen_iff.mp hU o h0
  let R := min (a/2) (b/2)
  have hR : 0 < R := lt_min (half_pos ha) (half_pos hb)
  have hRT₀ : closedBall (o,o) R ⊆ T₀ :=
    (closedBall_subset_ball ((min_le_left _ _).trans_lt (half_lt_self ha))).trans ha'
  have hRT : closedBall (o,o) R ⊆ T := hRT₀.trans hT₀T
  have hRU : closedBall o R ⊆ U :=
    (closedBall_subset_ball ((min_le_right _ _).trans_lt (half_lt_self hb))).trans hb'
  obtain ⟨m,hm,B,hB,hbounds⟩ := coordinateMetricSpeed_bounds_of_compact_positive
    (isCompact_closedBall o R) (hG.continuousOn.mono hRU) (fun u hu => hp u (hRU hu))
  have hExp0 : Exp (o,0) = o := hzero o hS0
  have hLog0 : Log (o,o) = 0 := by
    have hh := (hLeft (o,0) hS0).2
    change Log (o,Exp (o,0)) = 0 at hh
    rwa [hExp0] at hh
  obtain ⟨δ,hδ,hδR,hsmall⟩ := metricLog_shifted_small_ball_margin G Exp Log o hS hT
    hS0 hT0 hExp.continuousOn hLog.continuousOn hExp0 hLog0
    (hG.continuousOn.continuousAt (hU.mem_nhds h0)) hR hm hRT
  let φ : E → E → ℝ := fun x y => coordinateMetricSpeed G x (Log (x,y))
  let V : E → E → E := fun x y => (φ x y)⁻¹ • (Ray (1,(x,Log (x,y)))).2
  have hδR' : δ ≤ R := hδR.trans (half_le_self hR.le)
  refine ⟨δ,hδ,S,T,T₀,Exp,Log,Ray,hS,hT,hT₀,hS0,hT₀0,
    (closedBall_subset_closedBall hδR').trans hRT₀,hT₀T,hExp,hLog,hSmoothRay,hRight,hLeft,
    hzero,hscale,hFlow,hRev,hder,?_⟩
  intro x y hx hy
  have hpair (q : E) (hq : q ∈ closedBall o R) : (x,q) ∈ T := by
    apply hRT
    rw [mem_closedBall, Prod.dist_eq, max_le_iff]
    exact ⟨(mem_closedBall.mp hx).trans hδR',mem_closedBall.mp hq⟩
  obtain ⟨hxy,hmarg,hstay⟩ := hsmall x hx y hy
  have hxlog : Log (x,x) = 0 := by
    have hxx := (hsmall x hx x hx).1
    have hsx := ((hsmall x hx x hx).2.2 0 (by norm_num)).1
    have hxS : (x,(0:E)) ∈ S := by simpa [scaleSprayVelocity] using hsx
    simpa [hzero x hxS] using (hLeft (x,0) hxS).2
  have hφxx : φ x x = 0 := by unfold φ; rw [hxlog]; simp [coordinateMetricSpeed]
  let γ : ℝ → E := fun t => (Ray (t,(x,Log (x,y)))).1
  obtain ⟨hγ0,hγ1,hsmooth,hcost⟩ := hRay x y hxy
  change γ 0 = x at hγ0
  change γ 1 = y at hγ1
  have hγmap : MapsTo γ (Icc (0:ℝ) 1) (closedBall o R) := by
    intro t ht
    have ht' : |t| ≤ 1 := by rw [abs_of_nonneg ht.1]; exact ht.2
    have h := hstay t ht'
    have he := hscale (x,Log (x,y)) (hRight (x,y) hxy).1 t ht'
    change (Ray (t,(x,Log (x,y)))).1 ∈ closedBall o R
    rw [he]
    exact ball_subset_closedBall h.2
  have hφ' : ContinuousOn (fun p : E × E => coordinateMetricSpeed G p.1 (Log p)) T := hφ
  have hpin : ContinuousOn (fun q : E => (x,q)) (closedBall o R) :=
    (continuous_const.prodMk continuous_id).continuousOn
  have hMaps : MapsTo (fun q : E => (x,q)) (closedBall o R) T := hpair
  have hφc : ContinuousOn (φ x) (closedBall o R) := by
    exact metricLog_sliceContinuous (f := fun p : E × E => coordinateMetricSpeed G p.1 (Log p))
      (T := T) (D := closedBall o R) x hφ' hpair
  have hφnn : ∀ u ∈ closedBall o R, 0 ≤ φ x u := by
    intro u _
    exact Real.sqrt_nonneg _
  have hφd : ∀ u ∈ closedBall o R, φ x u ≠ 0 →
      HasFDerivAt (φ x) (innerSL ℝ (G u (V x u))) u :=
    by
      intro u hu hn
      have h := hder x u (hpair u hu) hn
      exact h.1
  have hunit : ∀ u ∈ closedBall o R, φ x u ≠ 0 → ⟪G u (V x u),V x u⟫_ℝ = 1 :=
    by
      intro u hu hn
      have h := hder x u (hpair u hu) hn
      exact h.2
  have hgap : |φ x (γ 1) - φ x (γ 0)| = φ x y := by
    rw [hγ0,hγ1,hφxx,sub_zero,abs_of_nonneg (hφn (x,y))]
  have hsmallx : ‖x-o‖ ≤ δ := by simpa [mem_closedBall,dist_eq_norm] using hx
  have hxR : x ∈ ball o R := (closedBall_subset_ball (by linarith)) hx
  have hstart : γ 0 ∈ ball o R := by rw [hγ0]; exact hxR
  have hstartsmall : ‖γ 0-o‖ ≤ δ := by rw [hγ0]; exact hsmallx
  have hmargin' : |φ x (γ 1) - φ x (γ 0)| ≤ m*(R-δ) := by rw [hgap]; exact hmarg
  have hcost' : (∫ t in (0:ℝ)..1, coordinateMetricSpeed G (γ t) (deriv γ t)) =
      |φ x (γ 1) - φ x (γ 0)| := by rw [hgap]; exact hcost
  have hres := intrinsic_shifted_scaled_length_infimum_eq_radialPotential
    (z := z) (G := G) (Q := Q) (φ := φ x) (T := V x) (γ := γ) (m := m) (r := δ)
    hm.le hs (hRU.trans hchart) (hG.continuousOn.mono hRU) hφc hφnn hφd
    (fun u hu => hp u (hRU hu)) (fun u hu => hsy u (hRU hu)) hunit
    (fun u hu w => (hbounds u hu w).1) (fun u hu => hpull u (hRU hu))
    hγmap (fun t ht => (hsmooth t ht).2) hstart hstartsmall hmargin' hcost'
  rw [hgap,hγ0,hγ1] at hres
  exact hres


end Falconer
