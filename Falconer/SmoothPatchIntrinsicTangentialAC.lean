import Falconer.SmoothPatchSharedTangentialAC
import Falconer.MetricLogShared

namespace Falconer
open Set Metric MeasureTheory Filter ChartedSpace
open scoped Topology ContDiff NNReal ENNReal InnerProductSpace Manifold
set_option maxHeartbeats 4000000 in
theorem exists_intrinsic_tangential_patch_ac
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

    ∃ δ > 0, ∃ Log : E × E → E,
      ContDiffOn ℝ ∞ Log (ball (0:E × E) δ) ∧
      (∀ p ∈ ball (0:E × E) δ, distLaw p = coordinateMetricSpeed G p.2 (Log (p.2,p.1))) ∧
      ∀ {n : ℕ}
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
    let A := {p ∈ K ×ˢ L | (ψ p.1,φ p.2) ∈ ball (0:E × E) δ ∧ ψ p.1 ≠ φ p.2 ∧
      Log (φ p.2,ψ p.1) ∈ LinearMap.range (fderiv ℝ φ p.2).toLinearMap}
    (((μ.restrict (ψ '' K)).prod (ν.restrict (φ '' L))).restrict
      ((fun p => (ψ p.1,φ p.2)) '' A)).map distLaw ≪ volume := by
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

  refine ⟨δ,hδp,Log,hLog.mono (fun p hp' => hsub (hpairs p hp').1),heq,?_⟩
  intro n ψ φ P Q hP hQ hψ hφ hiψ hiφ hcψ hcφ K L hK hL hKP hLQ μ ν _ _ s hss hμ hν hk
  have hh := smoothPatch_shared_metric_tangential_ac G U hU hp hsy Exp Log Ray S T
      (ball (0:E × E) δ) hS hT isOpen_ball (fun p hp' => hsub (hpairs p hp').1)
      hExp hLog hright hleft hzero
      (fun p hp' => ⟨(hRev p (hpairs p hp').1).2.2.1,
        (hRev p (hpairs p hp').1).2.2.2.1⟩)
      hGauss hG distLaw hLaw heq ψ φ P Q hP hQ hψ hφ hiψ hiφ hcψ hcφ K L hK hL hKP hLQ
      μ ν s hss hμ hν hk
  apply (Measure.absolutelyContinuous_of_le (Measure.map_mono (Measure.restrict_mono_set _ ?_) hLaw)).trans hh
  apply image_subset _ _
  rintro p ⟨hpKL,hcol,hne,hL⟩
  exact ⟨hpKL,⟨hcol,(hpairs _ hcol).2.1,(hpairs _ hcol).2.2.1,
    (hpairs _ hcol).2.2.2.1,(hpairs _ hcol).2.2.2.2,hne⟩,hL⟩

end Falconer
