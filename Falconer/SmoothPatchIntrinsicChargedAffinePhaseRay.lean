import Falconer.MetricLogAffineShared
import Falconer.RankMetricGlue
import Falconer.SmoothPatchLocalCollar
import Falconer.SmoothPatchTransverseLocal
import Falconer.SmoothPatchSharedTangentialAC
import Falconer.SmoothPatchCommonLogCovectors

open Set Metric MeasureTheory Filter ChartedSpace
open scoped Topology ContDiff InnerProductSpace Manifold NNReal
namespace Falconer
/-- True shared spray and phase collar certificate. Every field
belongs to the very same actual Exp/Log inherent in the charged
geometry, making the diffuse branch exact. -/
structure ActualSharedSprayCertificate {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [CompleteSpace E]
    (G : E→E→L[ℝ] E) (U : Set E) (Exp Log : E×E→E) (S T : Set (E×E))
    (Ray : ℝ×(E×E)→E×E) (δ : ℝ) (distLaw : E×E→ℝ) : Prop where
  exp_zero_mem : ((0:E),0)∈S
  log_zero_mem : ((0:E),0)∈T
  ray_smooth : ContDiffOn ℝ ∞ Ray (Ioo (-2:ℝ) 2 ×ˢ S)
  exp_zero : ∀ x,(x,0)∈S→Exp (x,0)=x
  ray_scale : ∀ z∈S,∀ t,|t|≤1→(Ray (t,z)).1=Exp (scaleSprayVelocity t z)
  ray_flow : ∀ z∈S,Ray (0,z)=z ∧ ∀ t∈Ioo (-2:ℝ) 2,
    (Ray (t,z)).1∈U ∧ HasDerivAt (fun s=>(Ray (s,z)).1) (Ray (t,z)).2 t ∧
    HasDerivAt (fun s=>(Ray (s,z)).2)
      (-metricSprayCoefficient G (Ray (t,z)).1 (Ray (t,z)).2 (Ray (t,z)).2) t
  ball_U : ball (0:E) δ⊆U
  symmetric : ∀ p∈ball (0:E×E) δ,distLaw p=distLaw p.swap
  initial_row : ∀ x y,(x,y)∈ball (0:E×E) δ→x≠y→
    0<coordinateMetricSpeed G x (Log (x,y)) ∧
    HasFDerivAt (fun u=>distLaw (u,y))
      (-(innerSL ℝ (G x (smoothPatchMetricDirection G Log (x,y))))) x
  actual_dist : ∀ p∈ball (0:E×E) δ,distLaw p=coordinateMetricSpeed G p.2 (Log (p.2,p.1))
set_option maxHeartbeats 4000000 in
theorem exists_intrinsic_charged_affine_phase_geometry_with_ray
    {E M : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] [TopologicalSpace M] [T2Space M]
    [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) 1 M]
    {Gorig : E→E→L[ℝ] E} {U : Set E} {Q : M→E→ℝ} (z : M) (o : E) (Lnorm : E≃L[ℝ] E)
    {scale : ℝ} (hs : 0 < scale) (hU : IsOpen U) (h0 : (0:E)∈U)
    (hchart : (fun u:E=>o+Lnorm u) '' U ⊆ (chartAt E z).target)
    (hGorig : ContinuousOn Gorig ((fun u:E=>o+Lnorm u) '' U))
    (hG : ContDiffOn ℝ ∞ (actualMetricAffinePullback Gorig o Lnorm) U)
    (hp : ∀ x∈U,∀ v≠0,0<⟪actualMetricAffinePullback Gorig o Lnorm x v,v⟫_ℝ)
    (hsy : ∀ x∈U,∀ v w,⟪actualMetricAffinePullback Gorig o Lnorm x v,w⟫_ℝ =
      ⟪actualMetricAffinePullback Gorig o Lnorm x w,v⟫_ℝ)
    (hpull : ∀ u∈(fun u:E=>o+Lnorm u) '' U,∀ v:E,
      ⟪Gorig u v,v⟫_ℝ = scale^2 * Q ((chartAt E z).symm u)
        (mfderivWithin 𝓘(ℝ,E) 𝓘(ℝ,E) (extChartAt 𝓘(ℝ,E) z).symm
          (range (𝓘(ℝ,E))) u v))
    (distLaw : E×E→ℝ) (hLaw : Measurable distLaw)
    (hIntrinsic : ∀ p:E×E,p.1∈U→p.2∈U→
      distLaw p=sInf ((fun P : IntrinsicPiecewisePath Q ((chartAt E z).symm (o+Lnorm p.2))
        ((chartAt E z).symm (o+Lnorm p.1))=>scale*P.length) '' univ)) :
    let G := actualMetricAffinePullback Gorig o Lnorm
    ∃ δ > 0, ∃ C > 0, ∃ Log : E × E → E, ∃ V : Set (E × E), ∃ Exp : E×E→E, ∃ S T : Set (E×E), ∃ Ray : ℝ×(E×E)→E×E,
      ActualSharedSprayCertificate G U Exp Log S T Ray δ distLaw ∧ IsOpen S ∧ IsOpen T ∧ ContDiffOn ℝ ∞ Exp S ∧ ContDiffOn ℝ ∞ Log T ∧
      (∀ p∈T,(p.1,Log p)∈S ∧ Exp (p.1,Log p)=p.2) ∧
      (∀ p∈S,(p.1,Exp p)∈T ∧ Log (p.1,Exp p)=p.2) ∧ V⊆T ∧
      V = ball (0:E×E) δ ∧ ball (0:E) δ ⊆ U ∧ IsOpen V ∧ Measurable (smoothPatchBorelDirection G Log V) ∧
      ContDiffOn ℝ ∞ Log V ∧ (∀ p ∈ V, distLaw p = distLaw (p.2,p.1)) ∧
      (∀ x y, (x,y) ∈ V → x ≠ y → 0 < coordinateMetricSpeed G x (Log (x,y)) ∧
        HasFDerivAt (fun u => distLaw (u,y))
          (-(innerSL ℝ (G x (smoothPatchMetricDirection G Log (x,y))))) x) ∧
      (∀ p ∈ ball (0:E×E) δ, distLaw p = coordinateMetricSpeed G p.2 (Log (p.2,p.1))) ∧
      (∀ {n : ℕ}
      (ψ φ : EuclideanSpace ℝ (Fin (n+1)) → E)
      (P Q : Set (EuclideanSpace ℝ (Fin (n+1))))
      (hP : IsOpen P) (hQ : IsOpen Q)
      (hψ : ContDiffOn ℝ ∞ ψ P) (hφ : ContDiffOn ℝ ∞ φ Q)
      (hiψ : InjOn ψ P) (hiφ : InjOn φ Q)
      (hcψ : ∀ u ∈ P, Function.Injective (fderiv ℝ ψ u))
      (hcφ : ∀ v ∈ Q, Function.Injective (fderiv ℝ φ v))
      (K L : Set (EuclideanSpace ℝ (Fin (n+1))))
      (hK : IsCompact K) (hL : IsCompact L)
      (hKP : K ⊆ P) (hLQ : L ⊆ Q)
      (μ ν : Measure E) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
      (s : ℝ≥0) (hss : ((n+1:ℕ):ℝ)*2-1 < 2*(s:ℝ))
      (hμ : FrostmanBound μ s) (hν : FrostmanBound ν s)
      (hk : 2 ≤ n+1),
    let A := {p ∈ K ×ˢ L | (ψ p.1,φ p.2) ∈ ball (0:E×E) δ ∧ ψ p.1 ≠ φ p.2 ∧
      Log (φ p.2,ψ p.1) ∈ LinearMap.range (fderiv ℝ φ p.2).toLinearMap}
    (((μ.restrict (ψ '' K)).prod (ν.restrict (φ '' L))).restrict
      ((fun p => (ψ p.1,φ p.2)) '' A)).map distLaw ≪ volume) ∧
      ∀ {n : ℕ} (ψ : EuclideanSpace ℝ (Fin n) → E) (x₀ : E)
        (u₀ : EuclideanSpace ℝ (Fin n)) (R r : ℝ) (hR : 0 < R) (hrδ : r ≤ δ),
      ContDiffOn ℝ ∞ ψ (ball u₀ R) → Function.Injective (fderiv ℝ ψ u₀) →
      x₀ ∈ ball (0:E) r → ψ u₀ ∈ ball (0:E) r → x₀ ≠ ψ u₀ →
      Log (ψ u₀,x₀) ∉ LinearMap.range (fderiv ℝ ψ u₀).toLinearMap →
      ∃ a > 0, a < R ∧ ∃ L > 0,
        let A := closedBall x₀ a
        let B := ψ '' closedBall u₀ a
        IsCompact A ∧ IsCompact B ∧ Disjoint A B ∧
        A ⊆ ball (0:E) r ∧ B ⊆ ball (0:E) r ∧ A ⊆ U ∧ B ⊆ U ∧
        ContinuousOn distLaw (A ×ˢ B) ∧ (∀ p ∈ A ×ˢ B, 0 < distLaw p) ∧
        (∀ x ∈ A, ∀ y ∈ B, (x,y) ∈ V ∧ (y,x) ∈ V ∧ x ≠ y ∧ Log (x,y) ≠ 0 ∧ Log (y,x) ≠ 0) ∧
        (∃ m > 0, ∃ M ≥ 0, ∀ x ∈ A ∪ B, ‖G x‖ ≤ M ∧ ∀ z : E, m*‖z‖ ≤ coordinateMetricSpeed G x z) ∧
        (∀ x ∈ A, ∀ y ∈ B, ∀ w ∈ B, dist y w ≤ L *
          dist (smoothPatchMetricDirection G Log (x,y)) (smoothPatchMetricDirection G Log (x,w))) ∧
        (∀ x ∈ A, ∀ z ∈ A, ∀ y ∈ B, x ≠ z → ∀ r ≥ 0,
          ‖smoothPatchMetricDirection G Log (y,x) - smoothPatchMetricDirection G Log (y,z)‖ ≤ r →
          ‖smoothPatchMetricDirection G Log (x,z) - smoothPatchMetricDirection G Log (x,y)‖ ≤ C*r/dist x z ∨
          ‖smoothPatchMetricDirection G Log (x,z) - (-smoothPatchMetricDirection G Log (x,y))‖ ≤ C*r/dist x z) := by
  intro G
  obtain ⟨D,hD,S,T,T₀,Exp,Log,Ray,hS,hT,hT₀,hS0,hT₀0,hδ,hsub,hExp,hLog,
    hRay,hright,hleft,hzero,hscale,hFlow,hRev,hGauss,hIntrinsicEq⟩ :=
    exists_metricLog_affine_intrinsic_shared z o Lnorm hs hU h0 hchart hGorig hG hp hsy hpull
  obtain ⟨a,ha,C,hC,hcap⟩ := smoothPatch_actual_uniform_twoPoint hU hG hp hsy
    Exp Log Ray 0 h0 hS hT hS0 (hsub hT₀0) hExp hLog hRay hzero hright hleft hscale hFlow
  obtain ⟨b,hb,hbU⟩ := Metric.isOpen_iff.mp hU 0 h0
  obtain ⟨c,hc,hcS⟩ := Metric.isOpen_iff.mp hS (0,0) hS0
  let δ := min D (min a (min b c))
  have hδp : 0 < δ := lt_min hD (lt_min ha (lt_min hb hc))
  have hδD : δ ≤ D := min_le_left _ _
  have hδa : δ ≤ a := (min_le_right _ _).trans (min_le_left _ _)
  have hδb : δ ≤ b := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hδc : δ ≤ c := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  let V := ball (0:E×E) δ
  have hV : IsOpen V := isOpen_ball
  have hball (p : E × E) (hp' : p ∈ V) :
      p.1 ∈ ball (0:E) δ ∧ p.2 ∈ ball (0:E) δ := by
    change p ∈ ball (0:E×E) δ at hp'
    rw [mem_ball, Prod.dist_eq, max_lt_iff] at hp'
    exact hp'
  have hpair (x y : E) (hx : x ∈ ball (0:E) δ) (hy : y ∈ ball (0:E) δ) : (x,y) ∈ V := by
    change (x,y) ∈ ball (0:E×E) δ
    rw [mem_ball,Prod.dist_eq,max_lt_iff]
    exact ⟨mem_ball.mp hx,mem_ball.mp hy⟩
  have hpairs (p : E × E) (hp' : p ∈ V) :
      p ∈ T₀ ∧ p.1 ∈ U ∧ p.2 ∈ U ∧ (p.1,0) ∈ S ∧ (p.2,0) ∈ S := by
    have hh := hball p hp'
    refine ⟨hδ (ball_subset_closedBall (ball_subset_ball hδD hp')),
      hbU (ball_subset_ball hδb hh.1),hbU (ball_subset_ball hδb hh.2),?_,?_⟩
    · apply hcS
      rw [mem_ball,Prod.dist_eq,max_lt_iff]
      exact ⟨(mem_ball.mp hh.1).trans_le hδc,by simpa using hc⟩
    · apply hcS
      rw [mem_ball,Prod.dist_eq,max_lt_iff]
      exact ⟨(mem_ball.mp hh.2).trans_le hδc,by simpa using hc⟩
  have heq (p : E × E) (hp' : p ∈ V) :
      distLaw p = coordinateMetricSpeed G p.2 (Log (p.2,p.1)) := by
    rw [hIntrinsic p (hpairs p hp').2.1 (hpairs p hp').2.2.1]
    exact hIntrinsicEq p.2 p.1 (ball_subset_closedBall (ball_subset_ball hδD (hball p hp').2))
      (ball_subset_closedBall (ball_subset_ball hδD (hball p hp').1))
  have hbase : MapsTo Prod.fst V U := fun p hp => (hpairs p hp).2.1
  have hL := hLog.mono (fun p hp => hsub (hpairs p hp).1)
  have hr : ∀ p ∈ V, Exp (p.1,Log p) = p.2 := fun p hp => (hright p (hsub (hpairs p hp).1)).2
  have hz : ∀ p ∈ V, Exp (p.1,0) = p.1 := fun p hp => hzero _ (hpairs p hp).2.2.2.1
  have hπ := smoothPatchBorelDirection_measurable hV hG hL hbase hp hr hz
  have hsm := (smoothPatch_metricDirection_smooth_offdiag hV hG hL hbase hp hr hz).2
  let V' := V ∩ {p : E × E | p.1 ≠ p.2}
  have hV' : IsOpen V' := hV.inter (isClosed_eq continuous_fst continuous_snd).isOpen_compl
  have hVswap : MapsTo Prod.swap V' V' := by
    intro p hp'
    exact ⟨hpair p.2 p.1 (hball p hp'.1).2 (hball p hp'.1).1,hp'.2.symm⟩
  let W := fun p : E × E => (Ray (1,(p.1,Log p))).2
  have hVpos (p : E × E) (hp' : p ∈ V') : 0 < coordinateMetricSpeed G p.1 (Log p) :=
    Real.sqrt_pos.2 (hp p.1 (hbase hp'.1) _
      (smoothPatch_log_nonzero_offdiag _ _ hp'.2 (hr _ hp'.1) (hz _ hp'.1)))
  have hrow (x y : E) (hxy : (x,y) ∈ V) (hne : x ≠ y) :
      0 < coordinateMetricSpeed G x (Log (x,y)) ∧
      HasFDerivAt (fun u => distLaw (u,y))
        (-(innerSL ℝ (G x (smoothPatchMetricDirection G Log (x,y))))) x := by
    refine ⟨hVpos (x,y) ⟨hxy,hne⟩,?_⟩
    exact (smoothPatch_distance_initial_row G Log W distLaw V' hV' hVswap
      (fun p hp' => heq p hp'.1) hVpos
      (fun p hp' => (hRev p (hpairs p hp'.1).1).2.2.2.1)
      (fun p hp' => (hGauss p.1 p.2 (hsub (hpairs p hp'.1).1) (hVpos p hp').ne').1)
      (fun p hp' => (hGauss p.1 p.2 (hsub (hpairs p hp'.1).1) (hVpos p hp').ne').2)
      x y ⟨hxy,hne⟩).1
  have hLawSym (p : E × E) (hp' : p ∈ V) : distLaw p = distLaw (p.2,p.1) := by
    by_cases hh : p.1 = p.2
    · congr 1
      exact Prod.ext hh hh.symm
    have hs := smoothPatch_reverse_radius_eq G Log p.1 p.2 (W p) (hVpos p ⟨hp',hh⟩)
      (hRev p (hpairs p hp').1).2.2.2.1
      (hGauss p.1 p.2 (hsub (hpairs p hp').1) (hVpos p ⟨hp',hh⟩).ne').2
    have hps : (p.2,p.1) ∈ V := hpair p.2 p.1 (hball p hp').2 (hball p hp').1
    rw [heq p hp',heq _ hps]
    exact hs.symm
  have hCert : ActualSharedSprayCertificate G U Exp Log S T Ray δ distLaw := ⟨hS0,hsub hT₀0,hRay,hzero,hscale,hFlow,
    (ball_subset_ball hδb).trans hbU,hLawSym,hrow,heq⟩
  refine ⟨δ,hδp,C,hC,Log,V,Exp,S,T,Ray,hCert,hS,hT,hExp,hLog,hright,hleft,(fun p hp'=>hsub (hpairs p hp').1),rfl,(ball_subset_ball hδb).trans hbU,hV,hπ,hL,hLawSym,hrow,heq,?_,?_⟩
  · intro n ψ φ P Q hP hQ hψ hφ hiψ hiφ hcψ hcφ K L hK hL hKP hLQ μ ν _ _ s hss hμ hν hk
    have hh := smoothPatch_shared_metric_tangential_ac G U hU hp hsy Exp Log Ray S T
      V hS hT hV (fun p hp' => hsub (hpairs p hp').1)
      hExp hLog hright hleft hzero
      (fun p hp' => ⟨(hRev p (hpairs p hp').1).2.2.1,(hRev p (hpairs p hp').1).2.2.2.1⟩)
      hGauss hG distLaw hLaw heq ψ φ P Q hP hQ hψ hφ hiψ hiφ hcψ hcφ K L hK hL hKP hLQ μ ν s hss hμ hν hk
    apply (Measure.absolutelyContinuous_of_le (Measure.map_mono (Measure.restrict_mono_set _ ?_) hLaw)).trans hh
    apply image_subset _ _
    rintro p ⟨hpKL,hcol,hne,hL⟩
    exact ⟨hpKL,⟨hcol,(hpairs _ hcol).2.1,(hpairs _ hcol).2.2.1,
      (hpairs _ hcol).2.2.2.1,(hpairs _ hcol).2.2.2.2,hne⟩,hL⟩
  ·
    intro n ψ x₀ u₀ R r hR hrδ hψ hCψ hx hy hsep htrans
    have hxy := hpair x₀ (ψ u₀) (ball_subset_ball hrδ hx) (ball_subset_ball hrδ hy)
    have ht := hsub (hpairs _ hxy).1
    let w := (Ray (1,(x₀,Log (x₀,ψ u₀)))).2
    let H := LinearMap.range (fderiv ℝ ψ u₀).toLinearMap
    have hrev := hRev (x₀,ψ u₀) (hpairs _ hxy).1
    have hw : w ∉ H := by
      intro hw
      apply htrans
      rw [hrev.2.2.2.1]
      exact H.neg_mem hw
    have hpos : 0 < coordinateMetricSpeed G x₀ (Log (x₀,ψ u₀)) :=
      Real.sqrt_pos.2 (hp x₀ (hbase hxy) _
        (smoothPatch_log_nonzero_offdiag _ _ hsep (hr _ hxy) (hz _ hxy)))
    obtain ⟨hg,hu⟩ := hGauss x₀ (ψ u₀) ht hpos.ne'
    have hker := smoothPatch_metricDirection_kernel hS hT hExp hLog hright x₀ (ψ u₀) w ht
      hpos.ne' hg hu hrev.2.2.2.2
    obtain ⟨d,hd,hdR,L,hLpos,hdisj,hpairs',hInv⟩ :=
      smoothPatch_transverse_neighborhood hV hsm ψ x₀ u₀ R hR hψ hxy hsep w H hw hker hCψ
        (fun t => ⟨t,rfl⟩)
    have hxN := isOpen_ball.mem_nhds hx
    have hyN := (hψ.contDiffAt (ball_mem_nhds _ hR)).continuousAt.preimage_mem_nhds
      (isOpen_ball.mem_nhds hy)
    obtain ⟨e,he,heX⟩ := Metric.mem_nhds_iff.mp hxN
    obtain ⟨f,hf,hfY⟩ := Metric.mem_nhds_iff.mp hyN
    let a' := min d (min (e/2) (f/2))
    have ha' : 0 < a' := lt_min hd (lt_min (half_pos he) (half_pos hf))
    have ha'd : a' ≤ d := min_le_left _ _
    have ha'e : a' < e := ((min_le_right _ _).trans (min_le_left _ _)).trans_lt (half_lt_self he)
    have ha'f : a' < f := ((min_le_right _ _).trans (min_le_right _ _)).trans_lt (half_lt_self hf)
    have hAr : closedBall x₀ a' ⊆ ball (0:E) r := (closedBall_subset_ball ha'e).trans heX
    have hBr : ψ '' closedBall u₀ a' ⊆ ball (0:E) r := by
      rintro _ ⟨v,hv,rfl⟩
      exact hfY (closedBall_subset_ball ha'f hv)
    have hA := hAr.trans (ball_subset_ball hrδ)
    have hB := hBr.trans (ball_subset_ball hrδ)
    have hA' := closedBall_subset_closedBall (x := x₀) ha'd
    have hB' := image_subset ψ (closedBall_subset_closedBall (x := u₀) ha'd)
    have hAc : IsCompact (closedBall x₀ a') := isCompact_closedBall _ _
    have hBc : IsCompact (ψ '' closedBall u₀ a') := (isCompact_closedBall _ _).image_of_continuousOn
      (hψ.continuousOn.mono (closedBall_subset_ball (ha'd.trans_lt hdR)))
    let W := closedBall x₀ a' ∪ ψ '' closedBall u₀ a'
    have hWc : IsCompact W := hAc.union hBc
    have hWU : W ⊆ U := (union_subset hA hB).trans ((ball_subset_ball hδb).trans hbU)
    obtain ⟨m,hm,M,hM,hcmp⟩ := coordinateMetricSpeed_bounds_of_compact_positive hWc
      (hG.continuousOn.mono hWU) (fun x hx => hp x (hWU hx))
    obtain ⟨J,hJ⟩ := hWc.exists_bound_of_continuousOn (hG.continuousOn.mono hWU)
    have hnon (x y : E) (hxy : (x,y) ∈ V) (hne : x ≠ y) : Log (x,y) ≠ 0 :=
      smoothPatch_log_nonzero_offdiag _ _ hne (hr _ hxy) (hz _ hxy)
    have hVs : MapsTo Prod.swap V V := fun p hp =>
      hpair p.2 p.1 (hball p hp).2 (hball p hp).1
    have hradCont : ContinuousOn (fun p : E × E => coordinateMetricSpeed G p.1 (Log p)) V := by
      unfold coordinateMetricSpeed
      exact ((((hG.continuousOn.comp continuous_fst.continuousOn hbase).clm_apply
        hL.continuousOn).inner hL.continuousOn)).sqrt
    have hDcont : ContinuousOn distLaw V := by
      apply (hradCont.comp (continuous_snd.prodMk continuous_fst).continuousOn hVs).congr
      intro p hp
      exact heq p hp
    have hprodV : (closedBall x₀ a') ×ˢ (ψ '' closedBall u₀ a') ⊆ V := fun p hp =>
      hpair p.1 p.2 (hA hp.1) (hB hp.2)
    have hDpos : ∀ p ∈ (closedBall x₀ a') ×ˢ (ψ '' closedBall u₀ a'),0 < distLaw p := by
      intro p hp'
      have hn : p.1 ≠ p.2 := fun he => Set.disjoint_left.mp (hdisj.mono hA' hB') hp'.1 (he ▸ hp'.2)
      rw [heq p (hprodV hp')]
      exact Real.sqrt_pos.2 (hp p.2 (hbase (hVs (hprodV hp'))) _ (hnon p.2 p.1 (hVs (hprodV hp')) hn.symm))
    refine ⟨a',ha',ha'd.trans_lt hdR,L,hLpos,hAc,hBc,
      hdisj.mono hA' hB',hAr,hBr,hA.trans ((ball_subset_ball hδb).trans hbU),
      hB.trans ((ball_subset_ball hδb).trans hbU),hDcont.mono hprodV,hDpos,?_,⟨m,hm,max 0 J,le_max_left _ _,fun x hx =>
        ⟨(hJ x hx).trans (le_max_right _ _),fun v => (hcmp x hx v).1⟩⟩,
      (fun x hx y hy w hw => hInv x (hA' hx) y (hB' hy) w (hB' hw)),?_⟩
    · intro x hx y hy
      have hp₁ := hpair x y (hA hx) (hB hy)
      have hp₂ := hpair y x (hB hy) (hA hx)
      have hne : x ≠ y := fun he => Set.disjoint_left.mp (hdisj.mono hA' hB') hx (he ▸ hy)
      exact ⟨hp₁,hp₂,hne,hnon x y hp₁ hne,hnon y x hp₂ hne.symm⟩
    · intro x hx z hz y hy hne r hr' hdir
      exact hcap x (closedBall_subset_closedBall hδa (ball_subset_closedBall (hA hx)))
        z (closedBall_subset_closedBall hδa (ball_subset_closedBall (hA hz)))
        y (closedBall_subset_closedBall hδa (ball_subset_closedBall (hB hy)))
        hne (fun h => Set.disjoint_left.mp (hdisj.mono hA' hB') hx (h ▸ hy))
        (fun h => Set.disjoint_left.mp (hdisj.mono hA' hB') hz (h ▸ hy)) r hr' hdir
end Falconer
