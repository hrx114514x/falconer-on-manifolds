import Falconer.SmoothPatchChartMixedRank
import Falconer.SmoothPatchRankOriginalLaw
import Falconer.SmoothPatchDirectionActual
import Falconer.MetricLogShared

/-! On the actual reverse-Gauss collar the equal exponential tangent
condition implies the Besov and Fourier law for original subpatches.
The distance law need only agree with the intrinsic logarithmic radius
on this open collar, not outside the patch. -/
open Set Filter Metric MeasureTheory ChartedSpace
open scoped Topology ContDiff InnerProductSpace ENNReal Manifold
namespace Falconer

set_option maxHeartbeats 3000000 in
theorem smoothPatch_shared_metric_original_rank_besov
    {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {n : ℕ}
    (G : E → E →L[ℝ] E) (U : Set E) (hU : IsOpen U)
    (hp : ∀ x ∈ U, ∀ v ≠ 0, 0 < ⟪G x v,v⟫_ℝ)
    (hsym : ∀ x ∈ U, ∀ v w, ⟪G x v,w⟫_ℝ = ⟪G x w,v⟫_ℝ)
    (Exp Log : E × E → E) (Ray : ℝ × (E × E) → E × E)
    (S T T₀ : Set (E × E)) (hS : IsOpen S) (hT : IsOpen T)
    (hT₀ : IsOpen T₀) (hsub : T₀ ⊆ T)
    (hExp : ContDiffOn ℝ ∞ Exp S) (hLog : ContDiffOn ℝ ∞ Log T)
    (hright : ∀ p ∈ T, (p.1,Log p) ∈ S ∧ Exp (p.1,Log p) = p.2)
    (hleft : ∀ p ∈ S, (p.1,Exp p) ∈ T ∧ Log (p.1,Exp p) = p.2)
    (hzero : ∀ x, (x,0) ∈ S → Exp (x,0) = x)
    (hrev : ∀ p ∈ T₀, (p.2,p.1) ∈ T ∧ Log (p.2,p.1) = -(Ray (1,(p.1,Log p))).2)
    (hGauss : ∀ a b, (a,b) ∈ T → coordinateMetricSpeed G a (Log (a,b)) ≠ 0 →
      HasFDerivAt (fun q => coordinateMetricSpeed G a (Log (a,q)))
        (innerSL ℝ (G b ((coordinateMetricSpeed G a (Log (a,b)))⁻¹ •
          (Ray (1,(a,Log (a,b)))).2))) b ∧
      ⟪G b ((coordinateMetricSpeed G a (Log (a,b)))⁻¹ • (Ray (1,(a,Log (a,b)))).2),
        (coordinateMetricSpeed G a (Log (a,b)))⁻¹ • (Ray (1,(a,Log (a,b)))).2⟫_ℝ = 1)
    (hG : ContDiffOn ℝ ∞ G U)
    (distLaw : E × E → ℝ) (hLaw : Measurable distLaw)
    (hLawEq : ∀ p ∈ T₀, distLaw p = coordinateMetricSpeed G p.2 (Log (p.2,p.1)))
    (u₀ v₀ : EuclideanSpace ℝ (Fin (n+1))) (a : ℝ) (ha : 0 < a)
    (ψ φ : EuclideanSpace ℝ (Fin (n+1)) → E)
    (hψ : ContDiffOn ℝ ∞ ψ (ball u₀ a)) (hφ : ContDiffOn ℝ ∞ φ (ball v₀ a))
    (hiψ : InjOn ψ (ball u₀ a)) (hiφ : InjOn φ (ball v₀ a))
    (H : Submodule ℝ E)
    (C K : EuclideanSpace ℝ (Fin (n+1)) →L[ℝ] E)
    (hC : HasFDerivAt ψ C u₀) (hK : HasFDerivAt φ K v₀)
    (hCi : Function.Injective C)
    (hCT : ∀ t, C t ∈ H.map
      (fderiv ℝ (fun z => Exp (φ v₀,z)) (Log (φ v₀,ψ u₀))).toLinearMap)
    (hKH : ∀ η ∈ H, ∃ w, K w = η)
    (hmap : ∀ p ∈ ball u₀ a ×ˢ ball v₀ a,
      (ψ p.1,φ p.2) ∈ T₀ ∧ ψ p.1 ∈ U ∧ φ p.2 ∈ U ∧
      (ψ p.1,0) ∈ S ∧ (φ p.2,0) ∈ S ∧ ψ p.1 ≠ φ p.2)
    (hk : 2 ≤ n+1) :
    ∃ e > 0, e < a ∧ ∀ (μ : Measure E) [IsFiniteMeasure μ]
      (ν : Measure E) [IsFiniteMeasure ν] (s : ℝ),
      0 ≤ s → ((n+1:ℕ):ℝ)*2-1 < 2*s →
      FrostmanBound μ s → FrostmanBound ν s →
      ∀ (A : Set E) (B : Set E), MeasurableSet A → MeasurableSet B →
      A ⊆ ψ '' closedBall u₀ (e/4) → B ⊆ φ '' closedBall v₀ (e/4) →
      let law := ((μ.prod ν).restrict (A ×ˢ B)).map distLaw
      ∃ θ : ℝ, 0 < θ ∧ θ < 1 ∧
        ∃ ρ : ℝ → ℝ, Measurable ρ ∧ Integrable ρ ∧ (∀ x, 0 ≤ ρ x) ∧
          law = volume.withDensity (fun x => ENNReal.ofReal (ρ x)) ∧
          ∃ D₀ C : ℝ, 0 ≤ D₀ ∧ 0 ≤ C ∧
            (∀ h : ℝ, (∫ x, |ρ (x+h)-ρ x|) ≤ D₀*|h|^θ) ∧
            (∀ r : ℝ, ‖spatialMeasureFourier law r‖ ≤ C*(1+|r|)^(-θ)) := by
  let W : Set (E × E) := T₀ ∩ (Prod.fst ⁻¹' U) ∩ (Prod.snd ⁻¹' U) ∩
    (fun p : E × E => (p.1,(0:E))) ⁻¹' S ∩
    (fun p : E × E => (p.2,(0:E))) ⁻¹' S ∩ {p : E × E | p.1 ≠ p.2}
  have hW : IsOpen W :=
    (((((hT₀.inter (hU.preimage continuous_fst)).inter (hU.preimage continuous_snd)).inter
      (hS.preimage (continuous_fst.prodMk continuous_const))).inter
      (hS.preimage (continuous_snd.prodMk continuous_const))).inter
      (isClosed_eq continuous_fst continuous_snd).isOpen_compl)
  have hm : MapsTo (fun p : (EuclideanSpace ℝ (Fin (n+1))) ×
      (EuclideanSpace ℝ (Fin (n+1))) => (ψ p.1,φ p.2)) (ball u₀ a ×ˢ ball v₀ a) W := by
    intro p hp'
    obtain ⟨ht,hxu,hyu,hxs,hys,hne⟩ := hmap p hp'
    exact ⟨⟨⟨⟨⟨ht,hxu⟩,hyu⟩,hxs⟩,hys⟩,hne⟩
  let V : Set (E × E) := (fun p : E × E => (p.2,p.1)) '' W
  have hs : MapsTo (fun p : E × E => (p.2,p.1)) W V := mapsTo_image _ _
  have hv (p : E × E) (hp' : p ∈ V) : (p.2,p.1) ∈ W := by
    obtain ⟨q,hq,he⟩ := hp'
    have hh := congrArg (fun r : E × E => (r.2,r.1)) he
    have heq : q = (p.2,p.1) := by simpa only [Prod.eta] using hh
    rw [← heq]
    exact hq
  have hf : ContDiffOn ℝ ∞ (fun p : E × E => coordinateMetricSpeed G p.2 (Log (p.2,p.1))) W := by
    apply (smoothPatch_metricRadius_smooth (G := G) (Log := Log) (U := U) (T := V)
      hG (hLog.mono ?_) ?_ ?_).comp (contDiff_snd.prodMk contDiff_fst).contDiffOn hs
    · intro p hp'
      exact (hrev _ (hv p hp').1.1.1.1.1).1
    · intro p hp'
      exact (hv p hp').1.1.1.2
    · intro p hp'
      have h := hv p hp'
      have ht : p ∈ T := (hrev _ h.1.1.1.1.1).1
      exact hp p.1 h.1.1.1.2 (Log p)
        (smoothPatch_log_nonzero_offdiag p.1 p.2 (Ne.symm h.2)
          (hright p ht).2 (hzero _ h.1.2))
  have hphase := smoothPatch_chart_phase_smooth _ W hf ψ φ u₀ v₀ a hψ hφ hm
  have heq : EqOn (fun p => distLaw (ψ p.1,φ p.2))
      (fun p => coordinateMetricSpeed G (φ p.2) (Log (φ p.2,ψ p.1)))
      (ball u₀ a ×ˢ ball v₀ a) := fun p hp' => hLawEq _ (hmap p hp').1
  have hd := hphase.congr heq
  apply smoothPatch_original_rank_local_besov distLaw hLaw u₀ v₀ a ha ψ φ
    (hψ.of_le (by simp)) (hφ.of_le (by simp)) hiψ hiφ hd _ hk
  intro t
  have hcenter := hmap (u₀,v₀) ⟨mem_ball_self ha,mem_ball_self ha⟩
  obtain ⟨ht,hxu,hyu,hxs,hys,hne⟩ := hcenter
  have hr := smoothPatch_mixed_rank_shared_collar G U hU hp hsym Exp Log Ray S T T₀
    hS hT hT₀ hsub hExp hLog hright hleft hzero hrev hGauss
    (ψ u₀) (φ v₀) ht hne hxu hyu hxs hys H 1 (by norm_num)
  have hr' := smoothPatch_metric_chart_bundled_rank G Log W hW hf ψ φ u₀ v₀ a ha
    C K _ H hC hK hCi hCT hKH hψ hφ hm (by simpa only [one_mul] using hr)
    t.1 (by have ht' := t.2.1; linarith)
  have heg : (fun p => distLaw (ψ p.1,φ p.2)) =ᶠ[𝓝 (u₀,v₀)]
      (fun p => coordinateMetricSpeed G (φ p.2) (Log (φ p.2,ψ p.1))) :=
    Filter.eventuallyEq_of_mem ((isOpen_ball.prod isOpen_ball).mem_nhds
      ⟨mem_ball_self ha,mem_ball_self ha⟩) heq
  rw [patchBundledMixed_eventuallyEq _ _ u₀ v₀ heg]
  exact hr'


set_option maxHeartbeats 4000000 in
/-- In manifold coordinates the shared intrinsic collar yields the
actual rank law for all charged charts mapping into a smaller open
ball.  The manifold path infimum is used as the distance observable
(with the same fixed metric scaling as the shared collar).
Measurability of this global observable remains explicit. -/
theorem exists_intrinsic_rank_metric_collar
    {E M : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] [TopologicalSpace M] [T2Space M]
    [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) 1 M]
    {G : E → E →L[ℝ] E} {U : Set E} {Q : M → E → ℝ} (z : M)
    {scale : ℝ} (hs : 0 < scale) (hU : IsOpen U) (h0 : (0:E) ∈ U)
    (hchart : U ⊆ (chartAt E z).target)
    (hG : ContDiffOn ℝ ∞ G U)
    (hp : ∀ x ∈ U, ∀ v ≠ 0, 0 < ⟪G x v,v⟫_ℝ)
    (hsy : ∀ x ∈ U, ∀ v w, ⟪G x v,w⟫_ℝ = ⟪G x w,v⟫_ℝ)
    (hpull : ∀ u ∈ U, ∀ v : E,
      ⟪G u v,v⟫_ℝ = scale^2 * Q ((chartAt E z).symm u)
        (mfderivWithin 𝓘(ℝ,E) 𝓘(ℝ,E) (extChartAt 𝓘(ℝ,E) z).symm
          (range (𝓘(ℝ,E))) u v))
    (distLaw : E × E → ℝ) (hLaw : Measurable distLaw)
    (hIntrinsic : ∀ p : E × E, p.1 ∈ U → p.2 ∈ U →
      distLaw p = sInf ((fun P : IntrinsicPiecewisePath Q ((chartAt E z).symm p.2)
          ((chartAt E z).symm p.1) => scale * P.length) '' univ)) :
    ∃ δ > 0, ∃ Exp Log : E × E → E,
      ContDiffOn ℝ ∞ Exp (ball (0:E × E) δ) ∧
      ContDiffOn ℝ ∞ Log (ball (0:E × E) δ) ∧
      (∀ p ∈ ball (0:E × E) δ, distLaw p =
        coordinateMetricSpeed G p.2 (Log (p.2,p.1))) ∧
      ∀ {n : ℕ}
    (u₀ v₀ : EuclideanSpace ℝ (Fin (n+1))) (a : ℝ) (ha : 0 < a)
    (ψ φ : EuclideanSpace ℝ (Fin (n+1)) → E)
    (hψ : ContDiffOn ℝ ∞ ψ (ball u₀ a)) (hφ : ContDiffOn ℝ ∞ φ (ball v₀ a))
    (hiψ : InjOn ψ (ball u₀ a)) (hiφ : InjOn φ (ball v₀ a))
    (H : Submodule ℝ E)
    (C K : EuclideanSpace ℝ (Fin (n+1)) →L[ℝ] E)
    (hC : HasFDerivAt ψ C u₀) (hK : HasFDerivAt φ K v₀)
    (hCi : Function.Injective C)
    (hCT : ∀ t, C t ∈ H.map
      (fderiv ℝ (fun z => Exp (φ v₀,z)) (Log (φ v₀,ψ u₀))).toLinearMap)
    (hKH : ∀ η ∈ H, ∃ w, K w = η)
    (hmap : ∀ p ∈ ball u₀ a ×ˢ ball v₀ a,
      (ψ p.1,φ p.2) ∈ ball (0:E × E) δ ∧ ψ p.1 ≠ φ p.2)
    (hk : 2 ≤ n+1),
    ∃ e > 0, e < a ∧ ∀ (μ : Measure E) [IsFiniteMeasure μ]
      (ν : Measure E) [IsFiniteMeasure ν] (s : ℝ),
      0 ≤ s → ((n+1:ℕ):ℝ)*2-1 < 2*s →
      FrostmanBound μ s → FrostmanBound ν s →
      ∀ (A : Set E) (B : Set E), MeasurableSet A → MeasurableSet B →
      A ⊆ ψ '' closedBall u₀ (e/4) → B ⊆ φ '' closedBall v₀ (e/4) →
      let law := ((μ.prod ν).restrict (A ×ˢ B)).map distLaw
      ∃ θ : ℝ, 0 < θ ∧ θ < 1 ∧
        ∃ ρ : ℝ → ℝ, Measurable ρ ∧ Integrable ρ ∧ (∀ x, 0 ≤ ρ x) ∧
          law = volume.withDensity (fun x => ENNReal.ofReal (ρ x)) ∧
          ∃ D₀ C : ℝ, 0 ≤ D₀ ∧ 0 ≤ C ∧
            (∀ h : ℝ, (∫ x, |ρ (x+h)-ρ x|) ≤ D₀*|h|^θ) ∧
            (∀ r : ℝ, ‖spatialMeasureFourier law r‖ ≤ C*(1+|r|)^(-θ)) := by
  obtain ⟨D,hD,S,T,T₀,Exp,Log,Ray,hS,hT,hT₀,hS0,hT₀0,hδ,hsub,hExp,hLog,
    hRay,hright,hleft,hzero,hscale,hFlow,hRev,hGauss,hIntrinsicEq⟩ :=
    exists_metricLog_intrinsic_shared z hs hU h0 hchart hG hp hsy hpull
  obtain ⟨b,hb,hbU⟩ := Metric.isOpen_iff.mp hU 0 h0
  obtain ⟨c,hc,hcS⟩ := Metric.isOpen_iff.mp hS (0,0) hS0
  let δ := min D (min b c)
  have hδp : 0 < δ := lt_min hD (lt_min hb hc)
  have hδD : δ ≤ D := min_le_left _ _
  have hδb : δ ≤ b := (min_le_right _ _).trans (min_le_left _ _)
  have hδc : δ ≤ c := (min_le_right _ _).trans (min_le_right _ _)
  have hball (p : E × E) (hp' : p ∈ ball (0:E × E) δ) :
      p.1 ∈ ball (0:E) δ ∧ p.2 ∈ ball (0:E) δ := by
    rw [mem_ball, Prod.dist_eq, max_lt_iff] at hp'
    exact hp'
  have hpairs (p : E × E) (hp' : p ∈ ball (0:E × E) δ) :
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
  have heq (p : E × E) (hp' : p ∈ ball (0:E × E) δ) :
      distLaw p = coordinateMetricSpeed G p.2 (Log (p.2,p.1)) := by
    rw [hIntrinsic p (hpairs p hp').2.1 (hpairs p hp').2.2.1]
    exact hIntrinsicEq p.2 p.1 (ball_subset_closedBall (ball_subset_ball hδD (hball p hp').2))
      (ball_subset_closedBall (ball_subset_ball hδD (hball p hp').1))
  refine ⟨δ,hδp,Exp,Log,hExp.mono (fun p hp' => ?_),hLog.mono (fun p hp' => hsub (hpairs p hp').1),
    heq,?_⟩
  · apply hcS
    exact ball_subset_ball hδc hp'
  · intro n u₀ v₀ a ha ψ φ hψ hφ hiψ hiφ H C K hC hK hCi hCT hKH hmap hk
    apply smoothPatch_shared_metric_original_rank_besov G U hU hp hsy Exp Log Ray S T
      (ball (0:E × E) δ) hS hT isOpen_ball (fun p hp' => hsub (hpairs p hp').1)
      hExp hLog hright hleft hzero
      (fun p hp' => ⟨(hRev p (hpairs p hp').1).2.2.1,
        (hRev p (hpairs p hp').1).2.2.2.1⟩)
      hGauss hG distLaw hLaw heq u₀ v₀ a ha ψ φ hψ hφ hiψ hiφ H C K hC hK hCi hCT hKH _ hk
    intro p hp'
    obtain ⟨hb',hne⟩ := hmap p hp'
    obtain ⟨_,hxu,hyu,hxs,hys⟩ := hpairs (ψ p.1,φ p.2) hb'
    exact ⟨hb',hxu,hyu,hxs,hys,hne⟩

end Falconer
