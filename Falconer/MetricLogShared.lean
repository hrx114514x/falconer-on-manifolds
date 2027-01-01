import Falconer.MetricLogIntrinsicLocal
import Falconer.MetricLogRayAssembly

/-! A single metric radius/log collar retaining the actual spray equation.
This lets the intrinsic distance and reversal statements refer to the same
joint inverse, rather than unrelated existential logarithms. -/
open Set Metric Filter MeasureTheory ChartedSpace
open scoped Manifold InnerProductSpace ContDiff Topology
namespace Falconer
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]

/-- A genuine diagonal collar with one log, one smooth ray, and its
positive radial coordinate. Off the singular zero set the unit covector
is derived from the actual metric spray via Gauss. -/
theorem exists_metricLog_radius_flow_collar
    {G : E → E →L[ℝ] E} {U : Set E}
    (hU : IsOpen U) (hG : ContDiffOn ℝ ∞ G U)
    (hp : ∀ x ∈ U, ∀ v ≠ 0, 0 < ⟪G x v,v⟫_ℝ)
    (hsym : ∀ x ∈ U, ∀ v w, ⟪G x v,w⟫_ℝ = ⟪G x w,v⟫_ℝ)
    (x₀ : E) (hx : x₀ ∈ U) :
    ∃ S T : Set (E × E), IsOpen S ∧ IsOpen T ∧ (x₀,0) ∈ S ∧ (x₀,x₀) ∈ T ∧
      ∃ Exp Log : E × E → E, ∃ Ray : ℝ × (E × E) → E × E,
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
        let φ : E × E → ℝ := fun p => coordinateMetricSpeed G p.1 (Log p)
        let V : E × E → E := fun p => (φ p)⁻¹ • (Ray (1,(p.1,Log p))).2
        ContinuousOn φ T ∧ (∀ p, 0 ≤ φ p) ∧ φ (x₀,x₀) = 0 ∧
        (∀ x y, (x,y) ∈ T → φ (x,y) ≠ 0 →
          HasFDerivAt (fun z => φ (x,z)) (innerSL ℝ (G y (V (x,y)))) y ∧
          ⟪G y (V (x,y)),V (x,y)⟫_ℝ = 1) ∧
        ∀ x y, (x,y) ∈ T →
          let γ := fun t : ℝ => (Ray (t,(x,Log (x,y)))).1
          γ 0 = x ∧ γ 1 = y ∧
          (∀ t ∈ Icc (0:ℝ) 1, γ t ∈ U ∧ ContDiffAt ℝ 1 γ t) ∧
          (∫ t in (0:ℝ)..1, coordinateMetricSpeed G (γ t) (deriv γ t)) = φ (x,y) := by
  obtain ⟨W,hW,hW0,Exp,Ray,hExp,hRay,hjet,hFlow⟩ :=
    exists_smooth_metricLocalExp_signed hU hG hp hx
  obtain ⟨S,T,hS,hT,hS0,hT0,hSW,Log,hL,hr,hl⟩ :=
    metricEndpoint_inverse_collar Exp W hW hExp hjet x₀ hW0
  have h0 : (0:ℝ) ∈ Ioo (-2:ℝ) 2 := by norm_num
  have h1 : (1:ℝ) ∈ Ioo (-2:ℝ) 2 := by norm_num
  have hbase (p : E × E) (hp' : p ∈ T) : p.1 ∈ U := by
    have h := hFlow (p.1,Log p) (hSW (hr p hp').1)
    simpa [h.1] using (h.2.2 0 h0).1
  let φ : E × E → ℝ := fun p => coordinateMetricSpeed G p.1 (Log p)
  have hφ : ContinuousOn φ T :=
    ((((hG.continuousOn.comp continuous_fst.continuousOn hbase).clm_apply
      hL.continuousOn).inner hL.continuousOn)).sqrt
  have hLog0 : Log (x₀,x₀) = 0 := by
    simpa [(hjet x₀ hW0).1] using (hl (x₀,0) hS0).2
  refine ⟨S,T,hS,hT,hS0,hT0,Exp,Log,Ray,hExp.mono hSW,hL,
    hRay.mono (fun p h => ⟨h.1,hSW h.2⟩),hr,hl,
    (fun x hx => (hjet x (hSW hx)).1),
    (fun z hz t ht => ((hFlow z (hSW hz)).2.1 t ht).2),
    (fun z hz => ⟨(hFlow z (hSW hz)).1,(hFlow z (hSW hz)).2.2⟩),hφ,
    (fun _ => Real.sqrt_nonneg _),?_,?_,?_⟩
  · simp [φ,coordinateMetricSpeed,hLog0]
  · intro x y hxy hnon
    let v := Log (x,y)
    have hv : v ≠ 0 := by
      intro h
      exact hnon (by simp [φ,coordinateMetricSpeed,v,h])
    have hvS : (x,v) ∈ S := (hr (x,y) hxy).1
    have hEy : Exp (x,v) = y := (hr (x,y) hxy).2
    have hpin (z : E) : ContDiffAt ℝ ∞ (fun w : E => (x,w)) z :=
      (contDiff_const.prodMk contDiff_id).contDiffAt
    have hE : DifferentiableAt ℝ (fun z => Exp (x,z)) v :=
      ((hExp.contDiffAt (hW.mem_nhds (hSW hvS))).comp v (hpin v)).differentiableAt (by simp)
    have hL' : DifferentiableAt ℝ (fun z => Log (x,z)) y :=
      ((hL.contDiffAt (hT.mem_nhds hxy)).comp y (hpin y)).differentiableAt (by simp)
    have hloc : ∀ᶠ z in 𝓝 y, Exp (x,Log (x,z)) = z := by
      have hcont : Continuous (fun z : E => (x,z)) := continuous_const.prodMk continuous_id
      filter_upwards [hcont.continuousAt.eventually_mem (hT.mem_nhds hxy)] with z hz
      exact (hr (x,z) hz).2
    have hh := metricLogGauss_actual_radius hU hG hp hsym W hW Exp Ray hRay hFlow
      x v (hSW hvS) (hbase (x,y) hxy) hv (fun z => Log (x,z)) _ _ hE.hasFDerivAt
      (hEy.symm ▸ hL'.hasFDerivAt) (by rw [hEy]) (hEy.symm ▸ hloc)
    rw [hEy] at hh
    exact hh
  · intro x y hxy
    let v := Log (x,y)
    have hvS : (x,v) ∈ W := hSW (hr (x,y) hxy).1
    obtain ⟨hzero,hscale,hflow⟩ := hFlow (x,v) hvS
    let γ : ℝ → E := fun t => (Ray (t,(x,v))).1
    have hγ0 : γ 0 = x := congrArg Prod.fst hzero
    have hγ1 : γ 1 = y := by
      have h := (hscale 1 (by norm_num)).2
      exact (show γ 1 = Exp (x,v) by simpa [γ,scaleSprayVelocity] using h).trans (hr (x,y) hxy).2
    refine ⟨hγ0,hγ1,?_,?_⟩
    · intro t ht
      have ht' : t ∈ Ioo (-2:ℝ) 2 := ⟨by linarith [ht.1],by linarith [ht.2]⟩
      refine ⟨(hflow t ht').1,?_⟩
      have ha : ContDiffAt ℝ ∞ (fun s : ℝ => (s,(x,v))) t :=
        (contDiff_id.prodMk contDiff_const).contDiffAt
      exact ((hRay.contDiffAt ((isOpen_Ioo.prod hW).mem_nhds ⟨ht',hvS⟩)).comp t ha).fst.of_le (by
        exact WithTop.coe_le_coe.mpr (show (1:ℕ∞) ≤ ⊤ from le_top))
    · have hc := metricLogRadius_ray_cost hU hG hp hsym γ (fun t => (Ray (t,(x,v))).2) hflow
      simpa [hγ0,hzero,φ,v] using hc


/-- Shrink the very same endpoint chart to retain reversal and signed scaling. -/
theorem metricLog_radius_flow_reverse
    {G : E → E →L[ℝ] E} {U : Set E}
    (hU : IsOpen U) (hG : ContDiffOn ℝ ∞ G U)
    (hp : ∀ x ∈ U, ∀ v ≠ 0, 0 < ⟪G x v,v⟫_ℝ)
    (x₀ : E) (S T : Set (E × E)) (hS : IsOpen S) (hT : IsOpen T)
    (hS0 : (x₀,0) ∈ S) (hT0 : (x₀,x₀) ∈ T)
    (Exp Log : E × E → E) (Ray : ℝ × (E × E) → E × E)
    (hL : ContDiffOn ℝ ∞ Log T)
    (hRay : ContDiffOn ℝ ∞ Ray (Ioo (-2:ℝ) 2 ×ˢ S))
    (hr : ∀ p ∈ T, (p.1,Log p) ∈ S ∧ Exp (p.1,Log p) = p.2)
    (hl : ∀ z ∈ S, (z.1,Exp z) ∈ T ∧ Log (z.1,Exp z) = z.2)
    (hzero : ∀ x, (x,0) ∈ S → Exp (x,0) = x)
    (hscale : ∀ z ∈ S, ∀ t, |t| ≤ 1 → (Ray (t,z)).1 = Exp (scaleSprayVelocity t z))
    (hF : ∀ z ∈ S, Ray (0,z) = z ∧
       ∀ t ∈ Ioo (-2:ℝ) 2, (Ray (t,z)).1 ∈ U ∧
          HasDerivAt (fun s => (Ray (s,z)).1) (Ray (t,z)).2 t ∧
          HasDerivAt (fun s => (Ray (s,z)).2)
            (-metricSprayCoefficient G (Ray (t,z)).1 (Ray (t,z)).2 (Ray (t,z)).2) t) :
    ∃ T₀ : Set (E × E), IsOpen T₀ ∧ (x₀,x₀) ∈ T₀ ∧ T₀ ⊆ T ∧
      ∀ p ∈ T₀,
        let z := (p.1,Log p)
        let w := (Ray (1,z)).2
        (Ray (1,z)).1 = p.2 ∧
        (∀ t : ℝ, |t| ≤ 1 → (p.1,(Ray (t,z)).1) ∈ T ∧
          Log (p.1,(Ray (t,z)).1) = t • Log p) ∧
        (p.2,p.1) ∈ T ∧ Log (p.2,p.1) = -w ∧
        fderiv ℝ (fun y : E => Log (p.1,y)) p.2 w = Log p := by
  have h1 : (1:ℝ) ∈ Ioo (-2:ℝ) 2 := by norm_num
  have hstat := metricRay_zero_velocity hU hG hp Ray S hF x₀ hS0 h1
  have hc : ContinuousOn (fun p => Ray (1,p)) S :=
    hRay.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun p h => ⟨h1,h⟩)
  obtain ⟨V,hV,hV0,hVS,hrevS⟩ := metricRay_reverse_open_collar Ray hS x₀ hS0 hc hstat
  obtain ⟨r,hrpos,hrsub⟩ := Metric.isOpen_iff.mp hV (x₀,0) hV0
  let T₀ : Set (E × E) := T ∩ (fun p => (p.1,Log p)) ⁻¹' ball (x₀,0) r
  have hT₀ : IsOpen T₀ :=
    (continuous_fst.continuousOn.prodMk hL.continuousOn).isOpen_inter_preimage hT isOpen_ball
  have hLog0 : Log (x₀,x₀) = 0 := by
    simpa [hzero x₀ hS0] using (hl (x₀,0) hS0).2
  have hT₀0 : (x₀,x₀) ∈ T₀ := by
    refine ⟨hT0,?_⟩
    change (x₀,Log (x₀,x₀)) ∈ ball (x₀,0) r
    rw [hLog0]
    exact mem_ball_self hrpos
  refine ⟨T₀,hT₀,hT₀0,inter_subset_left,?_⟩
  intro p hp'
  dsimp only
  let z := (p.1,Log p)
  have hzball : z ∈ ball (x₀,0) r := hp'.2
  have hzV := hrsub hzball
  have hzS := hVS hzV
  have hscaled (t : ℝ) (ht : |t| ≤ 1) :
      scaleSprayVelocity t z ∈ S :=
    hVS (hrsub (metricLog_scale_ball x₀ r z hzball t ht))
  have hend : (Ray (1,z)).1 = p.2 := by
    have he := hscale z hzS 1 (by norm_num)
    simpa [z,scaleSprayVelocity,(hr p hp'.1).2] using he
  have hscaledLog (t : ℝ) (ht : |t| ≤ 1) :
      (p.1,(Ray (t,z)).1) ∈ T ∧ Log (p.1,(Ray (t,z)).1) = t • Log p := by
    have he := hscale z hzS t ht
    have hi := hl (scaleSprayVelocity t z) (hscaled t ht)
    simpa [scaleSprayVelocity,z,he] using hi
  have hrevMem : scaleSprayVelocity (-1) (Ray (1,z)) ∈ S := hrevS z hzV
  have hrevExp := metricRay_reverse_endpoint hU hG hp Ray S hF z hzS hrevMem
  have hrevExp' : Exp (scaleSprayVelocity (-1) (Ray (1,z))) = z.1 := by
    have he := hscale _ hrevMem 1 (by norm_num)
    rw [hrevExp] at he
    simpa [scaleSprayVelocity] using he.symm
  have hre : (p.2,p.1) ∈ T ∧ Log (p.2,p.1) = -(Ray (1,z)).2 := by
    have hi := hl _ hrevMem
    rw [hrevExp'] at hi
    simpa [scaleSprayVelocity,z,hend] using hi
  have hγ := ((hF z hzS).2 1 h1).2.1
  have hpin : ContDiffAt ℝ ∞ (fun y : E => (p.1,y)) p.2 :=
    (contDiff_const.prodMk contDiff_id).contDiffAt
  have hdiff : DifferentiableAt ℝ (fun y : E => Log (p.1,y)) p.2 :=
    (((hL p hp'.1).contDiffAt (hT.mem_nhds hp'.1)).comp p.2 hpin).differentiableAt (by simp)
  have hD : HasFDerivAt (fun y : E => Log (p.1,y))
      (fderiv ℝ (fun y : E => Log (p.1,y)) p.2) (Ray (1,z)).1 := hend ▸ hdiff.hasFDerivAt
  have hrad := metricLog_radial_derivative (fun t => (Ray (t,z)).1)
    (fun y : E => Log (p.1,y)) _ (Log p) (Ray (1,z)).2 hγ hD
    (fun t ht => (hscaledLog t (abs_le.mpr ⟨by linarith [ht.1],ht.2⟩)).2)
  exact ⟨hend,hscaledLog,hre.1,hre.2,hrad⟩

variable {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ,E) 1 M]

set_option maxHeartbeats 1800000 in
theorem exists_metricLog_intrinsic_shared
    {G : E → E →L[ℝ] E} {U : Set E} {Q : M → E → ℝ} (z : M)
    {scale : ℝ} (hs : 0 < scale) (hU : IsOpen U) (h0 : (0:E) ∈ U)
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
      IsOpen S ∧ IsOpen T ∧ IsOpen T₀ ∧ (0,0) ∈ S ∧ (0,0) ∈ T₀ ∧
      closedBall (0:E × E) δ ⊆ T₀ ∧ T₀ ⊆ T ∧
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
      ∀ x y : E, x ∈ closedBall (0:E) δ → y ∈ closedBall (0:E) δ →
        sInf ((fun P : IntrinsicPiecewisePath Q ((chartAt E z).symm x)
          ((chartAt E z).symm y) => scale * P.length) '' univ) =
          coordinateMetricSpeed G x (Log (x,y)) := by
  obtain ⟨S,T,hS,hT,hS0,hT0,Exp,Log,Ray,hExp,hLog,hSmoothRay,hRight,hLeft,hzero,hscale,hFlow,
    hφ,hφn,_,hder,hRay⟩ := exists_metricLog_radius_flow_collar hU hG hp hsy (0:E) h0
  obtain ⟨T₀,hT₀,hT₀0,hT₀T,hRev⟩ := metricLog_radius_flow_reverse hU hG hp (0:E)
    S T hS hT hS0 hT0 Exp Log Ray hLog hSmoothRay hRight hLeft hzero hscale hFlow
  obtain ⟨a,ha,ha'⟩ := Metric.isOpen_iff.mp hT₀ (0,0) hT₀0
  obtain ⟨b,hb,hb'⟩ := Metric.isOpen_iff.mp hU 0 h0
  let R := min (a/2) (b/2)
  have hR : 0 < R := lt_min (half_pos ha) (half_pos hb)
  have hRT₀ : closedBall (0:E × E) R ⊆ T₀ :=
    (closedBall_subset_ball ((min_le_left _ _).trans_lt (half_lt_self ha))).trans ha'
  have hRT : closedBall (0:E × E) R ⊆ T := hRT₀.trans hT₀T
  have hRU : closedBall (0:E) R ⊆ U :=
    (closedBall_subset_ball ((min_le_right _ _).trans_lt (half_lt_self hb))).trans hb'
  obtain ⟨m,hm,B,hB,hbounds⟩ := coordinateMetricSpeed_bounds_of_compact_positive
    (isCompact_closedBall (0:E) R) (hG.continuousOn.mono hRU) (fun u hu => hp u (hRU hu))
  have hExp0 : Exp (0,0) = 0 := hzero 0 hS0
  have hLog0 : Log (0,0) = 0 := by
    have hh := (hLeft (0,0) hS0).2
    change Log (0,Exp (0,0)) = 0 at hh
    rwa [hExp0] at hh
  obtain ⟨δ,hδ,hδR,hsmall⟩ := metricLog_small_ball_margin G Exp Log hS hT
    hS0 hT0 hExp.continuousOn hLog.continuousOn hExp0 hLog0
    (hG.continuousOn.continuousAt (hU.mem_nhds h0)) hR hm hRT
  let φ : E → E → ℝ := fun x y => coordinateMetricSpeed G x (Log (x,y))
  let V : E → E → E := fun x y => (φ x y)⁻¹ • (Ray (1,(x,Log (x,y)))).2
  have hδR' : δ ≤ R := hδR.trans (half_le_self hR.le)
  refine ⟨δ,hδ,S,T,T₀,Exp,Log,Ray,hS,hT,hT₀,hS0,hT₀0,
    (closedBall_subset_closedBall hδR').trans hRT₀,hT₀T,hExp,hLog,hSmoothRay,hRight,hLeft,
    hzero,hscale,hFlow,hRev,hder,?_⟩
  intro x y hx hy
  have hpair (q : E) (hq : q ∈ closedBall (0:E) R) : (x,q) ∈ T := by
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
  have hγmap : MapsTo γ (Icc (0:ℝ) 1) (closedBall (0:E) R) := by
    intro t ht
    have ht' : |t| ≤ 1 := by rw [abs_of_nonneg ht.1]; exact ht.2
    have h := hstay t ht'
    have he := hscale (x,Log (x,y)) (hRight (x,y) hxy).1 t ht'
    change (Ray (t,(x,Log (x,y)))).1 ∈ closedBall (0:E) R
    rw [he]
    exact ball_subset_closedBall h.2
  have hφ' : ContinuousOn (fun p : E × E => coordinateMetricSpeed G p.1 (Log p)) T := hφ
  have hpin : ContinuousOn (fun q : E => (x,q)) (closedBall (0:E) R) :=
    (continuous_const.prodMk continuous_id).continuousOn
  have hMaps : MapsTo (fun q : E => (x,q)) (closedBall (0:E) R) T := hpair
  have hφc : ContinuousOn (φ x) (closedBall (0:E) R) := by
    exact metricLog_sliceContinuous (f := fun p : E × E => coordinateMetricSpeed G p.1 (Log p))
      (T := T) (D := closedBall (0:E) R) x hφ' hpair
  have hφnn : ∀ u ∈ closedBall (0:E) R, 0 ≤ φ x u := by
    intro u _
    exact Real.sqrt_nonneg _
  have hφd : ∀ u ∈ closedBall (0:E) R, φ x u ≠ 0 →
      HasFDerivAt (φ x) (innerSL ℝ (G u (V x u))) u :=
    by
      intro u hu hn
      have h := hder x u (hpair u hu) hn
      exact h.1
  have hunit : ∀ u ∈ closedBall (0:E) R, φ x u ≠ 0 → ⟪G u (V x u),V x u⟫_ℝ = 1 :=
    by
      intro u hu hn
      have h := hder x u (hpair u hu) hn
      exact h.2
  have hgap : |φ x (γ 1) - φ x (γ 0)| = φ x y := by
    rw [hγ0,hγ1,hφxx,sub_zero,abs_of_nonneg (hφn (x,y))]
  have hsmallx : ‖x‖ ≤ δ := by simpa using hx
  have hxR : x ∈ ball (0:E) R := (closedBall_subset_ball (by linarith)) hx
  have hstart : γ 0 ∈ ball (0:E) R := by rw [hγ0]; exact hxR
  have hstartsmall : ‖γ 0‖ ≤ δ := by rw [hγ0]; exact hsmallx
  have hmargin' : |φ x (γ 1) - φ x (γ 0)| ≤ m*(R-δ) := by rw [hgap]; exact hmarg
  have hcost' : (∫ t in (0:ℝ)..1, coordinateMetricSpeed G (γ t) (deriv γ t)) =
      |φ x (γ 1) - φ x (γ 0)| := by rw [hgap]; exact hcost
  have hres := intrinsic_scaled_length_infimum_eq_radialPotential
    (z := z) (G := G) (Q := Q) (φ := φ x) (T := V x) (γ := γ) (m := m) (r := δ)
    hm.le hs (hRU.trans hchart) (hG.continuousOn.mono hRU) hφc hφnn hφd
    (fun u hu => hp u (hRU hu)) (fun u hu => hsy u (hRU hu)) hunit
    (fun u hu w => (hbounds u hu w).1) (fun u hu => hpull u (hRU hu))
    hγmap (fun t ht => (hsmooth t ht).2) hstart hstartsmall hmargin' hcost'
  rw [hgap,hγ0,hγ1] at hres
  exact hres


end Falconer
