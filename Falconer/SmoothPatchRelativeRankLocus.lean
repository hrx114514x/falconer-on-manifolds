import Falconer.RankMetricGlue
import Falconer.SmoothPatchRankLocusLaw

open Set Metric MeasureTheory Filter ChartedSpace
open scoped ENNReal ContDiff Topology InnerProductSpace Manifold
namespace Falconer

/-- An injective compact chart has actual relative image neighborhoods,
even when the image has empty interior in the ambient space. -/
theorem smoothPatch_compact_image_relative_ball
    {V X : Type*} [MetricSpace V] [MetricSpace X]
    (ψ : V → X) (K : Set V) (hK : IsCompact K)
    (hψ : ContinuousOn ψ K) (hi : InjOn ψ K)
    (u : V) (hu : u ∈ K) (a : ℝ) (ha : 0 < a) :
    ∃ r > 0, (ψ '' K) ∩ closedBall (ψ u) r ⊆ ψ '' closedBall u a := by
  let B := ψ '' (K \ ball u a)
  have hB : IsCompact B := (hK.diff isOpen_ball).image_of_continuousOn (hψ.mono diff_subset)
  have hnot : ψ u ∉ B := by
    rintro ⟨v,hv,hvu⟩
    have he := hi hv.1 hu hvu
    exact hv.2 (he.symm ▸ mem_ball_self ha)
  obtain ⟨r,hr,hsub⟩ := Metric.mem_nhds_iff.mp (hB.isClosed.isOpen_compl.mem_nhds hnot)
  refine ⟨r/2,half_pos hr,?_⟩
  rintro x ⟨⟨v,hv,rfl⟩,hx⟩
  refine ⟨v,?_ ,rfl⟩
  by_contra hn
  have hbad : ψ v ∈ B := ⟨v,⟨hv,fun h => hn (ball_subset_closedBall h)⟩,rfl⟩
  exact (hsub (closedBall_subset_ball (half_lt_self hr) hx)) hbad

/-- The original compactly chart-supported laws have AC on any subset
of the good parameter-pair locus for which the genuine chart-ball
distance laws are AC. No ambient open chart-image hypothesis. -/
theorem smoothPatch_chart_rank_locus_ac
    {E V W : Type*} [MetricSpace E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] [MetricSpace V] [MetricSpace W]
    (μ ν : Measure E) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (D : E × E → ℝ) (hD : Measurable D)
    (ψ : V → E) (φ : W → E) (K : Set V) (L : Set W)
    (hK : IsCompact K) (hL : IsCompact L)
    (hψ : ContinuousOn ψ K) (hφ : ContinuousOn φ L)
    (hiψ : InjOn ψ K) (hiφ : InjOn φ L)
    (S : Set (V × W)) (hS : S ⊆ K ×ˢ L)
    (hLocal : ∀ p ∈ S, ∃ a > 0, ∃ b > 0,
      ∀ A B : Set E, MeasurableSet A → MeasurableSet B →
        A ⊆ ψ '' closedBall p.1 a → B ⊆ φ '' closedBall p.2 b →
        ((μ.prod ν).restrict (A ×ˢ B)).map D ≪ volume) :
    (((μ.restrict (ψ '' K)).prod (ν.restrict (φ '' L))).restrict
      ((fun p : V × W => (ψ p.1,φ p.2)) '' S)).map D ≪ volume := by
  let α := μ.restrict (ψ '' K)
  let β := ν.restrict (φ '' L)
  apply smoothPatch_rectangles_map_ac_on_locus α β D hD volume
  rintro _ ⟨p,hp,rfl⟩
  obtain ⟨a,ha,b,hb,hac⟩ := hLocal p hp
  obtain ⟨r,hr,hrsub⟩ := smoothPatch_compact_image_relative_ball ψ K hK hψ hiψ p.1 (hS hp).1 a ha
  obtain ⟨t,ht,htsub⟩ := smoothPatch_compact_image_relative_ball φ L hL hφ hiφ p.2 (hS hp).2 b hb
  let q := min r t
  have hq : 0 < q := lt_min hr ht
  let A := closedBall (ψ p.1) q ∩ ψ '' K
  let B := closedBall (φ p.2) q ∩ φ '' L
  have hA : MeasurableSet A := isClosed_closedBall.measurableSet.inter
    (hK.image_of_continuousOn hψ).measurableSet
  have hB : MeasurableSet B := isClosed_closedBall.measurableSet.inter
    (hL.image_of_continuousOn hφ).measurableSet
  refine ⟨q,hq,?_⟩
  rw [show α = μ.restrict (ψ '' K) from rfl,show β = ν.restrict (φ '' L) from rfl,
    Measure.restrict_restrict isClosed_closedBall.measurableSet,
    Measure.restrict_restrict isClosed_closedBall.measurableSet,Measure.prod_restrict]
  exact hac A B hA hB
    (fun x hx => hrsub ⟨hx.2,closedBall_subset_closedBall (min_le_left r t) hx.1⟩)
    (fun x hx => htsub ⟨hx.2,closedBall_subset_closedBall (min_le_right r t) hx.1⟩)

set_option maxHeartbeats 3000000 in
theorem exists_intrinsic_equal_tangent_locus_ac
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
      ∀ {n : ℕ} (hk : 2 ≤ n+1)
        (ψ φ : EuclideanSpace ℝ (Fin (n+1)) → E)
        (P Q : Set (EuclideanSpace ℝ (Fin (n+1))))
        (hP : IsOpen P) (hQ : IsOpen Q)
        (hψ : ContDiffOn ℝ ∞ ψ P) (hφ : ContDiffOn ℝ ∞ φ Q)
        (hiψ : InjOn ψ P) (hiφ : InjOn φ Q)
        (hcψ : ∀ u ∈ P, Function.Injective (fderiv ℝ ψ u))
        (K L : Set (EuclideanSpace ℝ (Fin (n+1))))
        (hK : IsCompact K) (hL : IsCompact L)
        (hKP : K ⊆ P) (hLQ : L ⊆ Q)
        (μ ν : Measure E) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
        (s : ℝ) (hsp : 0 ≤ s) (hss : ((n+1:ℕ):ℝ)*2-1 < 2*s)
        (hμ : FrostmanBound μ s) (hν : FrostmanBound ν s),
      let S := {p ∈ K ×ˢ L | (ψ p.1,φ p.2) ∈ ball (0:E × E) δ ∧ ψ p.1 ≠ φ p.2 ∧
        LinearMap.range (fderiv ℝ ψ p.1).toLinearMap =
          (LinearMap.range (fderiv ℝ φ p.2).toLinearMap).map
            (fderiv ℝ (fun z => Exp (φ p.2,z)) (Log (φ p.2,ψ p.1))).toLinearMap}
      (((μ.restrict (ψ '' K)).prod (ν.restrict (φ '' L))).restrict
        ((fun p => (ψ p.1,φ p.2)) '' S)).map distLaw ≪ volume := by
  obtain ⟨δ,hδ,Exp,Log,hExp,hLog,hEq,hRank⟩ :=
    exists_intrinsic_rank_metric_collar z hs hU h0 hchart hG hp hsy hpull distLaw hLaw hIntrinsic
  refine ⟨δ,hδ,Exp,Log,?_⟩
  intro n hk ψ φ P Q hP hQ hψ hφ hiψ hiφ hcψ K L hK hL hKP hLQ μ ν _ _ s hsp hss hμ hν
  dsimp
  apply smoothPatch_chart_rank_locus_ac μ ν distLaw hLaw ψ φ K L hK hL
    (hψ.continuousOn.mono hKP) (hφ.continuousOn.mono hLQ) (hiψ.mono hKP) (hiφ.mono hLQ)
    _ (fun p hp => hp.1)
  intro p hp'
  obtain ⟨hpKL,hcol,hne,htan⟩ := hp'
  have hu := hKP hpKL.1
  have hv := hLQ hpKL.2
  have hdψ := hψ.contDiffAt (hP.mem_nhds hu)
  have hdφ := hφ.contDiffAt (hQ.mem_nhds hv)
  let g := fun q : EuclideanSpace ℝ (Fin (n+1)) × EuclideanSpace ℝ (Fin (n+1)) =>
    (ψ q.1,φ q.2)
  have hg : ContinuousAt g p := (hdψ.continuousAt.comp continuous_fst.continuousAt).prodMk
    (hdφ.continuousAt.comp continuous_snd.continuousAt)
  let V := ball (0:E × E) δ ∩ {p : E × E | p.1 ≠ p.2}
  have hV : IsOpen V := isOpen_ball.inter (isClosed_eq continuous_fst continuous_snd).isOpen_compl
  have he : g ⁻¹' V ∈ 𝓝 p := hg.preimage_mem_nhds (hV.mem_nhds ⟨hcol,hne⟩)
  have hn : P ×ˢ Q ∩ g ⁻¹' V ∈ 𝓝 p :=
    inter_mem ((hP.prod hQ).mem_nhds ⟨hu,hv⟩) he
  obtain ⟨a,ha,haSub⟩ := Metric.mem_nhds_iff.mp hn
  have haMap (q : EuclideanSpace ℝ (Fin (n+1)) × EuclideanSpace ℝ (Fin (n+1)))
      (hq : q ∈ ball p.1 a ×ˢ ball p.2 a) : q ∈ P ×ˢ Q ∩ g ⁻¹' V := by
    apply haSub
    rw [mem_ball,Prod.dist_eq,max_lt_iff]
    exact ⟨mem_ball.mp hq.1,mem_ball.mp hq.2⟩
  have haP : ball p.1 a ⊆ P := fun x hx =>
    (haMap (x,p.2) ⟨hx,mem_ball_self ha⟩).1.1
  have haQ : ball p.2 a ⊆ Q := fun y hy =>
    (haMap (p.1,y) ⟨mem_ball_self ha,hy⟩).1.2
  let H := LinearMap.range (fderiv ℝ φ p.2).toLinearMap
  obtain ⟨e,he,heA,hLocal⟩ := hRank p.1 p.2 a ha ψ φ
    (hψ.mono haP) (hφ.mono haQ) (hiψ.mono haP) (hiφ.mono haQ)
    H (fderiv ℝ ψ p.1) (fderiv ℝ φ p.2)
    (hdψ.differentiableAt (by simp)).hasFDerivAt (hdφ.differentiableAt (by simp)).hasFDerivAt
    (hcψ _ hu) (fun t => by rw [← htan]; exact ⟨t,rfl⟩)
    (fun η hη => hη) (fun q hq => (haMap q hq).2) hk
  refine ⟨e/4,by positivity,e/4,by positivity,?_⟩
  intro A B hA hB hAs hBs
  obtain ⟨θ,hθ,hθ',ρ,hρm,hρi,hρp,hlaw,D₀,C,hD₀,hC,hmod,hdec⟩ :=
    hLocal μ ν s hsp hss hμ hν A B hA hB hAs hBs
  rw [hlaw]
  exact withDensity_absolutelyContinuous _ _

end Falconer
