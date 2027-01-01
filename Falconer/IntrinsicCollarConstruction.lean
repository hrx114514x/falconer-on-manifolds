import Falconer.IntrinsicMetricTopology

open Set Metric MeasureTheory ChartedSpace
open scoped Manifold InnerProductSpace Topology
namespace Falconer
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- Compactness gives uniform coercivity and a uniform upper speed bound
without normalization of the metric tensor at the chart center. -/
theorem coordinateMetricSpeed_bounds_of_compact_positive
    {G : E → E →L[ℝ] E} {K : Set E}
    (hK : IsCompact K) (hG : ContinuousOn G K)
    (hp : ∀ x ∈ K, ∀ v ≠ 0, 0 < ⟪G x v,v⟫_ℝ) :
    ∃ m > (0:ℝ), ∃ B > (0:ℝ), ∀ x ∈ K, ∀ v : E,
      m*‖v‖ ≤ coordinateMetricSpeed G x v ∧ coordinateMetricSpeed G x v ≤ B*‖v‖ := by
  let S := K ×ˢ sphere (0:E) 1
  let f := fun p : E × E => coordinateMetricSpeed G p.1 p.2
  have hS : IsCompact S := hK.prod (isCompact_sphere _ _)
  have hf : ContinuousOn f S := by
    unfold f coordinateMetricSpeed
    have hmap : MapsTo Prod.fst S K := fun p hp => hp.1
    exact (((hG.comp continuous_fst.continuousOn hmap).clm_apply
      continuous_snd.continuousOn).inner continuous_snd.continuousOn).sqrt
  have hpos (p : E × E) (h : p ∈ S) : 0 < f p := by
    have hn : ‖p.2‖ = 1 := by simpa using h.2
    have hv : p.2 ≠ 0 := by
      intro hz
      rw [hz,norm_zero] at hn
      norm_num at hn
    exact Real.sqrt_pos.2 (hp _ h.1 _ hv)
  have hbound : ∃ m > (0:ℝ), ∃ B > (0:ℝ), ∀ p ∈ S, m ≤ f p ∧ f p ≤ B := by
    by_cases hs : S.Nonempty
    · obtain ⟨p,hp,hmin⟩ := hS.exists_isMinOn hs hf
      obtain ⟨q,hq,hmax⟩ := hS.exists_isMaxOn hs hf
      exact ⟨f p,hpos _ hp,f q,hpos _ hq,fun z hz => ⟨hmin hz,hmax hz⟩⟩
    · exact ⟨1,zero_lt_one,1,zero_lt_one,fun z hz => (hs ⟨z,hz⟩).elim⟩
  obtain ⟨m,hm,B,hB,hmb⟩ := hbound
  refine ⟨m,hm,B,hB,?_⟩
  intro x hx v
  by_cases hv : v = 0
  · simp [hv,coordinateMetricSpeed]
  have hn : 0 < ‖v‖ := norm_pos_iff.mpr hv
  let w := ‖v‖⁻¹ • v
  have hw : ‖w‖ = 1 := by
    simp [w,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hn),inv_mul_cancel₀ hn.ne']
  have hmem : (x,w) ∈ S := ⟨hx,by simpa using hw⟩
  have hrep : ‖v‖ • w = v := by
    simp [w,smul_smul,mul_inv_cancel₀ hn.ne']
  have he : coordinateMetricSpeed G x v = ‖v‖ * f (x,w) := by
    calc
      _ = coordinateMetricSpeed G x (‖v‖ • w) := congrArg (coordinateMetricSpeed G x) hrep.symm
      _ = _ := by rw [coordinateMetricSpeed_smul,abs_of_nonneg hn.le]
  rw [he]
  constructor
  · rw [mul_comm m]
    exact mul_le_mul_of_nonneg_left (hmb _ hmem).1 hn.le
  · rw [mul_comm B]
    exact mul_le_mul_of_nonneg_left (hmb _ hmem).2 hn.le

variable {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ,E) 1 M]
variable {Q : M → E → ℝ}

/-- On a centered chart, continuous positive pullbacks produce a genuine
quantitative intrinsic collar without a supplied ellipticity constant. -/
theorem exists_intrinsicMetricCollar_of_positive_pullback {z : M}
    (hz : chartAt E z z = 0) {U : Set E}
    (hU : IsOpen U) (h0 : (0:E) ∈ U)
    (hchart : U ⊆ (chartAt E z).target)
    (G : E → E →L[ℝ] E) (hG : ContinuousOn G U)
    (hp : ∀ x ∈ U, ∀ v ≠ 0, 0 < ⟪G x v,v⟫_ℝ)
    (hpull : ∀ u ∈ U, ∀ v : E,
      ⟪G u v,v⟫_ℝ = Q ((chartAt E z).symm u)
        (mfderivWithin 𝓘(ℝ,E) 𝓘(ℝ,E) (extChartAt 𝓘(ℝ,E) z).symm
          (range (𝓘(ℝ,E))) u v)) :
    ∃ C : IntrinsicMetricCollar Q, C.z = z ∧ C.scale = 1 ∧ C.G = G ∧ z ∈ C.carrier := by
  obtain ⟨a,ha,hab⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds h0)
  let R := a/2
  let r := R/4
  have hR : 0 < R := half_pos ha
  have hr : 0 < r := by dsimp [r]; positivity
  have hRU : closedBall (0:E) R ⊆ U := fun x hx =>
    hab (mem_ball.mpr ((mem_closedBall.mp hx).trans_lt (half_lt_self ha)))
  obtain ⟨m,hm,B,hB,hb⟩ := coordinateMetricSpeed_bounds_of_compact_positive
    (isCompact_closedBall (0:E) R) (hG.mono hRU) (fun x hx => hp x (hRU hx))
  let C : IntrinsicMetricCollar Q :=
    { z := z, R := R, r := r, m := m, B := B, scale := 1,
      hr := hr, hsmall := by dsimp [r]; linarith,
      hm := hm, hB := hB, hs := zero_lt_one, hR := hRU.trans hchart,
      G := G, hG := hG.mono hRU, hb := hb,
      hpull := fun u hu v => by simpa using hpull u (hRU hu) v }
  refine ⟨C,rfl,rfl,rfl,?_⟩
  change z ∈ (chartAt E z).symm '' ball (0:E) r
  refine ⟨0,mem_ball_self hr,?_⟩
  rw [← hz]
  exact (chartAt E z).left_inv (mem_chart_source E z)

/-- A centered atlas equipped with actual continuous positive metric
pullbacks supplies the collar cover needed for the intrinsic metric theorem. -/
theorem intrinsicMetricCollar_cover_of_centered_pullback
    (hz : ∀ z : M, chartAt E z z = 0)
    (G : M → E → E →L[ℝ] E)
    (hG : ∀ z : M, ContinuousOn (G z) (chartAt E z).target)
    (hp : ∀ z : M, ∀ x ∈ (chartAt E z).target, ∀ v ≠ 0, 0 < ⟪G z x v,v⟫_ℝ)
    (hpull : ∀ z : M, ∀ u ∈ (chartAt E z).target, ∀ v : E,
      ⟪G z u v,v⟫_ℝ = Q ((chartAt E z).symm u)
        (mfderivWithin 𝓘(ℝ,E) 𝓘(ℝ,E) (extChartAt 𝓘(ℝ,E) z).symm
          (range (𝓘(ℝ,E))) u v)) :
    ∀ z : M, ∃ C : IntrinsicMetricCollar Q, z ∈ C.carrier := by
  intro z
  have h0 : (0:E) ∈ (chartAt E z).target := by
    rw [← hz z]
    exact (chartAt E z).map_source (mem_chart_source E z)
  obtain ⟨C,_,_,_,hzC⟩ := exists_intrinsicMetricCollar_of_positive_pullback
    (hz z) (chartAt E z).open_target h0 (Subset.rfl) (G z) (hG z) (hp z) (hpull z)
  exact ⟨C,hzC⟩

/-- Positivity need only be imposed on the actual tangent quadratic form.
The inverse chart derivative is injective, so positivity survives pullback. -/
theorem positive_chart_pullback_of_tangent (hQ : ∀ x : M, ∀ v ≠ 0, 0 < Q x v)
    {z : M} {u : E} (hu : u ∈ (chartAt E z).target)
    (G : E → E →L[ℝ] E)
    (hpull : ∀ v : E, ⟪G u v,v⟫_ℝ = Q ((chartAt E z).symm u)
        (mfderivWithin 𝓘(ℝ,E) 𝓘(ℝ,E) (extChartAt 𝓘(ℝ,E) z).symm
          (range (𝓘(ℝ,E))) u v)) :
    ∀ v ≠ 0, 0 < ⟪G u v,v⟫_ℝ := by
  intro v hv
  have hu' : u ∈ (extChartAt 𝓘(ℝ,E) z).target := by
    simpa [extChartAt_target,modelWithCornersSelf_coe,Function.id_def] using hu
  have hcomp := mfderiv_extChartAt_comp_mfderivWithin_extChartAt_symm
    (I := 𝓘(ℝ,E)) hu'
  rw [hpull]
  apply hQ
  intro hzero
  have he := congrArg (fun A : E →L[ℝ] E => A v) hcomp
  change (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) (extChartAt 𝓘(ℝ,E) z) ((extChartAt 𝓘(ℝ,E) z).symm u))
    ((mfderivWithin 𝓘(ℝ,E) 𝓘(ℝ,E) (extChartAt 𝓘(ℝ,E) z).symm
      (range (𝓘(ℝ,E))) u) v) = v at he
  rw [hzero,map_zero] at he
  exact hv he.symm

/-- The positive tangent form and continuous local pullback provide the
cover, not merely a separate postulated coercivity condition. -/
theorem intrinsicMetricCollar_cover_of_tangent_positive
    (hz : ∀ z : M, chartAt E z z = 0)
    (hQ : ∀ x : M, ∀ v ≠ 0, 0 < Q x v)
    (G : M → E → E →L[ℝ] E)
    (hG : ∀ z : M, ContinuousOn (G z) (chartAt E z).target)
    (hpull : ∀ z : M, ∀ u ∈ (chartAt E z).target, ∀ v : E,
      ⟪G z u v,v⟫_ℝ = Q ((chartAt E z).symm u)
        (mfderivWithin 𝓘(ℝ,E) 𝓘(ℝ,E) (extChartAt 𝓘(ℝ,E) z).symm
          (range (𝓘(ℝ,E))) u v)) :
    ∀ z : M, ∃ C : IntrinsicMetricCollar Q, z ∈ C.carrier :=
  intrinsicMetricCollar_cover_of_centered_pullback hz G hG
    (fun z x hx => positive_chart_pullback_of_tangent hQ hx (G z) (hpull z x hx)) hpull

/-- Quadratic homogeneity of the tangent form follows from the exact
chart operator identity and the inverse derivative identity. -/
theorem tangent_quadratic_laws_of_pullback
    (G : M → E → E →L[ℝ] E)
    (hpull : ∀ z : M, ∀ u ∈ (chartAt E z).target, ∀ v : E,
      ⟪G z u v,v⟫_ℝ = Q ((chartAt E z).symm u)
        (mfderivWithin 𝓘(ℝ,E) 𝓘(ℝ,E) (extChartAt 𝓘(ℝ,E) z).symm
          (range (𝓘(ℝ,E))) u v)) :
    (∀ p, Q p 0 = 0) ∧ (∀ p v, Q p (-v) = Q p v) ∧
      (∀ p v, Q p ((2:ℝ) • v) = 4 * Q p v) := by
  have hform (p : M) :
    ∀ v : E, Q p v =
      ⟪G p (chartAt E p p)
        ((mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) (extChartAt 𝓘(ℝ,E) p) p) v),
        (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) (extChartAt 𝓘(ℝ,E) p) p) v⟫_ℝ := by
    intro v
    have hsrc : p ∈ (extChartAt 𝓘(ℝ,E) p).source := by
      rw [extChartAt_source]
      exact mem_chart_source E p
    have h := mfderivWithin_extChartAt_symm_comp_mfderiv_extChartAt'
      (I := 𝓘(ℝ,E)) hsrc
    have hv := congrArg (fun A : E →L[ℝ] E => A v) h
    change (mfderivWithin 𝓘(ℝ,E) 𝓘(ℝ,E) (extChartAt 𝓘(ℝ,E) p).symm
      (range (𝓘(ℝ,E))) (extChartAt 𝓘(ℝ,E) p p))
        ((mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) (extChartAt 𝓘(ℝ,E) p) p) v) = v at hv
    have ht := hpull p (chartAt E p p) ((chartAt E p).map_source (mem_chart_source E p))
      ((mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) (extChartAt 𝓘(ℝ,E) p) p) v)
    rw [(chartAt E p).left_inv (mem_chart_source E p)] at ht
    have hu : extChartAt 𝓘(ℝ,E) p p = chartAt E p p := rfl
    rw [hu] at hv
    exact (congrArg (Q p) hv.symm).trans ht.symm
  refine ⟨fun p => ?_,fun p v => ?_,fun p v => ?_⟩
  · rw [hform]
    simp
  · rw [hform p (-v),hform p v]
    simp
  · rw [hform p ((2:ℝ) • v),hform p v]
    simp only [map_smul,real_inner_smul_left,real_inner_smul_right]
    ring

/-- Resulting intrinsic metric, with no prescribed normalized coordinate
form and with distance given by the actual piecewise smooth length infimum. -/
noncomputable def intrinsicMetricSpace_of_centered_positive_pullback [PreconnectedSpace M]
    (hz : ∀ z : M, chartAt E z z = 0)
    (hQ : ∀ x : M, ∀ v ≠ 0, 0 < Q x v)
    (G : M → E → E →L[ℝ] E)
    (hG : ∀ z : M, ContinuousOn (G z) (chartAt E z).target)
    (hpull : ∀ z : M, ∀ u ∈ (chartAt E z).target, ∀ v : E,
      ⟪G z u v,v⟫_ℝ = Q ((chartAt E z).symm u)
        (mfderivWithin 𝓘(ℝ,E) 𝓘(ℝ,E) (extChartAt 𝓘(ℝ,E) z).symm
          (range (𝓘(ℝ,E))) u v)) : MetricSpace M :=
  let laws := tangent_quadratic_laws_of_pullback G hpull
  intrinsicMetricSpace_of_collar_cover laws.1 laws.2.1 laws.2.2
    (intrinsicMetricCollar_cover_of_tangent_positive hz hQ G hG hpull)

/-- The induced intrinsic metric preserves Hausdorff dimension in every
small collar. -/
theorem intrinsicMetricSpace_of_centered_positive_pullback_dimH [PreconnectedSpace M]
    (hz : ∀ z : M, chartAt E z z = 0)
    (hQ : ∀ x : M, ∀ v ≠ 0, 0 < Q x v)
    (G : M → E → E →L[ℝ] E)
    (hG : ∀ z : M, ContinuousOn (G z) (chartAt E z).target)
    (hpull : ∀ z : M, ∀ u ∈ (chartAt E z).target, ∀ v : E,
      ⟪G z u v,v⟫_ℝ = Q ((chartAt E z).symm u)
        (mfderivWithin 𝓘(ℝ,E) 𝓘(ℝ,E) (extChartAt 𝓘(ℝ,E) z).symm
          (range (𝓘(ℝ,E))) u v))
    (C : IntrinsicMetricCollar Q) (S : Set E) (hS : S ⊆ closedBall (0:E) C.r) :
    letI : MetricSpace M := intrinsicMetricSpace_of_centered_positive_pullback
      hz hQ G hG hpull
    dimH ((chartAt E C.z).symm '' S) = dimH S :=
  let laws := tangent_quadratic_laws_of_pullback G hpull
  intrinsicMetricSpace_of_collar_cover_dimH laws.1 laws.2.1 laws.2.2
    (intrinsicMetricCollar_cover_of_tangent_positive hz hQ G hG hpull) C S hS

end Falconer
