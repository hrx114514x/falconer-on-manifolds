import Falconer.ActualAffineSamePhaseExtrema
import Falconer.ActualAffineIntrinsicInversePartition
import Falconer.ActualRetainedUniformParallel
open Set Metric MeasureTheory ChartedSpace
open scoped Manifold ContDiff InnerProductSpace
namespace Falconer
noncomputable section
variable {E M : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace M] [T2Space M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) 1 M]
/-- The precise actual normalized intrinsic phase and stationary angle
used by the local parity theorem. The phase is not a separate assumed
distance representation: its existence is constructed from the genuine
affine intrinsic inverse partition below. -/
structure ActualAffinePhaseWitness (Q : M→E→ℝ) (scale : ℝ) (z : M) (o:E) (L:E≃L[ℝ] E)
    (ε a : ℝ) (O : Set E) (Φ : E×E→ℝ) (w₀ : FixedFrameMorseParameter E→E) : Prop where
  a_pos : 0<a
  a_small : a≤ε/2
  open_angle : IsOpen O
  sphere_angle : ∀ q:E,‖q‖=1→q∈O
  smooth_phase : ContDiffOn ℝ ∞ Φ (O×ˢball (0:E) (9*(a/80)))
  measurable_angle : Measurable w₀
  normalized_phase : ∃ Ψ : ℝ×(E×E)→ℝ,
    ContDiffOn ℝ ∞ Ψ (Ioo (-ε) ε×ˢ(O×ˢball (0:E) (1/4))) ∧
    (∀ q∈O,∀ x∈ball (0:E) (1/4),Ψ (0,(q,x))=⟪x,radialNormalize q⟫_ℝ) ∧
    (∀ w x,w∈O→x∈ball (0:E) (9*(a/80))→Φ (w,x)=a*Ψ (a,(w,a⁻¹ • x))) ∧
    (∀ f∈Icc (-(ε/2)) (ε/2)×ˢretainedCompactSegments (closedBall (0:E) (1/80)) (2*(1/80:ℝ)),
      ‖w₀ f‖=1 ∧ zoomAngularGradient Ψ f.1 ((w₀ f,f.2.1),f.2.2)=0 ∧ 0<zoomInversePhase Ψ f (w₀ f)) ∧
    (∀ f∈Icc (-(ε/2)) (ε/2)×ˢretainedCompactSegments (closedBall (0:E) (1/80)) (2*(1/80:ℝ)),∀ w:E,‖w‖=1→
      (zoomAngularGradient Ψ f.1 ((w,f.2.1),f.2.2)=0 ↔ w=w₀ f ∨ w= -w₀ f))
  critical_path : ∀ w∈O,‖w‖=1→∀ x∈closedBall (0:E) (a/80),∀ y∈closedBall (0:E) (a/80),
      fderiv ℝ (fun u=>Φ (u,y)-Φ (u,x)) w=0 →
      sInf ((fun path:IntrinsicPiecewisePath Q ((chartAt E z).symm (o+L x))
        ((chartAt E z).symm (o+L y))=>scale*path.length) '' univ)=|Φ (w,y)-Φ (w,x)|
  extrema : ∀ x∈closedBall (0:E) (a/80),∀ y∈closedBall (0:E) (a/80),
      let d := sInf ((fun path:IntrinsicPiecewisePath Q ((chartAt E z).symm (o+L x))
        ((chartAt E z).symm (o+L y))=>scale*path.length) '' univ)
      let f := fun w=>Φ (w,y)-Φ (w,x)
      ∃ w:E,‖w‖=1 ∧ f w=d ∧ f (-w)= -d ∧ ∀ w:E,‖w‖=1→ -d≤f w ∧ f w≤d
  touch : ∀ p∈Icc (-(ε/2)) (ε/2)×ˢretainedCompactSegments (closedBall (0:E) (1/80)) (2*(1/80:ℝ)),
      p.1=a → 0<p.2.2.1 → ‖w₀ p‖=1 ∧ Φ (w₀ p,a • (p.2.1+p.2.2.1 • p.2.2.2))-Φ (w₀ p,a • p.2.1)=
        actualAffineIntrinsicZoomDistance Q scale z o L p

theorem exists_actual_affine_phase_witness
    (n : ℕ) [Fact (Module.finrank ℝ E=n+1)]
    [HasContDiffBump E] [HasContDiffBump (FixedFrameMorseParameter E)]
    [HasContDiffBump (FixedFrameMorseParameter E × EuclideanSpace ℝ (Fin n))]
    {Gorig : E→E→L[ℝ] E} {U : Set E}
    {z : M} {Q : M→E→ℝ} {scale : ℝ}
    (o:E) (L:E≃L[ℝ] E) (hs : 0<scale) (hUchart : (fun u:E=>o+L u) '' U⊆(chartAt E z).target)
    (hGorig : ContinuousOn Gorig ((fun u:E=>o+L u) '' U))
    (hpull : ∀ u∈(fun u:E=>o+L u) '' U,∀ v:E,
      ⟪Gorig u v,v⟫_ℝ=scale^2*Q ((chartAt E z).symm u)
        (mfderivWithin 𝓘(ℝ,E) 𝓘(ℝ,E) (extChartAt 𝓘(ℝ,E) z).symm (range (𝓘(ℝ,E))) u v))
    (hU : IsOpen U) (hG : ContDiffOn ℝ ∞ (actualMetricAffinePullback Gorig o L) U)
    (hp : ∀ x∈U,∀ v≠0,0<⟪actualMetricAffinePullback Gorig o L x v,v⟫_ℝ)
    (hsy : ∀ x∈U,∀ v w,⟪actualMetricAffinePullback Gorig o L x v,w⟫_ℝ=⟪actualMetricAffinePullback Gorig o L x w,v⟫_ℝ)
    (h0 : (0:E)∈U) (hG0 : actualMetricAffinePullback Gorig o L 0=ContinuousLinearMap.id ℝ E)
    (hnz : ∃ x:E,‖x‖≠0) :
    ∃ ε a : ℝ,∃ O : Set E,∃ Φ : E×E→ℝ,∃ w₀ : FixedFrameMorseParameter E→E,
      ActualAffinePhaseWitness Q scale z o L ε a O Φ w₀ := by
  let C := {w:E | (1/2:ℝ)≤‖w‖}∩closedBall (0:E) 2
  let O := {w:E | (1/2:ℝ)<‖w‖}∩ball (0:E) 2
  have hC : IsCompact C := (isCompact_closedBall _ _).inter_left (isClosed_le continuous_const continuous_norm)
  have hC₀ : ∀ q∈C,q≠0 := by
    intro q hq h
    have h1 : (1/2:ℝ)≤‖q‖ := hq.1
    rw [h,norm_zero] at h1
    norm_num at h1
  have hO : IsOpen O := (isOpen_lt continuous_const continuous_norm).inter isOpen_ball
  have hOC : O⊆C := by
    intro q hq
    have hq' : (1/2:ℝ)<‖q‖ := hq.1
    exact ⟨hq'.le,ball_subset_closedBall hq.2⟩
  have hSphere : ∀ q:E,‖q‖=1→q∈O := by
    intro q hq
    change (1/2:ℝ)<‖q‖ ∧ q∈ball (0:E) 2
    rw [mem_ball,dist_zero_right,hq]
    norm_num
  let K := retainedCompactSegments (closedBall (0:E) (1/80)) (2*(1/80:ℝ))
  have hK := retainedCompactSegments_compact (isCompact_closedBall (0:E) (1/80)) (2*(1/80:ℝ))
  have hends : ∀ p∈K,p.1∈closedBall (0:E) (1/80) ∧ p.1+p.2.1 • p.2.2∈closedBall (0:E) (1/80) := fun p hp=>⟨hp.1.1,hp.2⟩
  have hunit : ∀ p∈K,‖p.2.2‖=1 := fun p hp=>by simpa [mem_sphere,dist_zero_right] using hp.1.2.2
  obtain ⟨ε,hε,Ψ,N,χ,e,T,b,A,S,g,w₀,h,HΨ,Hflat,Hinv,Hodd,Hframe,Hwm,Hwc,Hhc,Hroot,Hclass,Hheight,Hsmooth,Hχ,Hcommon,Hcollar,Hout,Hg,HS,Hphys,Cinv,hCinv,HB⟩ :=
    actual_affine_intrinsic_positive_inverse_partition n 0 o L hs hUchart hGorig hpull hU hG hp hsy h0 hG0 hC hC₀ hO hOC hSphere hnz hK hends hunit
  let a := ε/4
  have ha : 0<a := by positivity
  have haε : a≤ε/2 := by dsimp [a]; linarith
  obtain ⟨Φ,hΦ,hscale,hinv,hodd,hcrit,hphys⟩ := Hphys a ⟨ha,by dsimp [a]; linarith⟩
  have hExt := actualAffineIntrinsic_same_phase_signed_extrema z Q scale o L hO hOC hC₀ hSphere hnz
    (show 0<a/80 by positivity) Φ hΦ hinv hodd hcrit
  refine ⟨ε,a,O,Φ,w₀,⟨ha,haε,hO,hSphere,hΦ,Hwm,?_,hcrit,hExt,?_⟩⟩
  · exact ⟨Ψ,HΨ,Hflat,hscale,fun f hf=>⟨(Hroot f hf).1,(Hroot f hf).2.1,by rw [(Hroot f hf).2.2.1]; exact (Hroot f hf).2.2.2⟩,Hclass⟩
  · intro p hp hpa hlen
    have h := Hroot p hp
    obtain ⟨hD,hF⟩ := hphys p hp hpa
    refine ⟨h.1,?_⟩
    rw [hF _ (hSphere _ h.1),h.2.2.1,hD,abs_of_pos hlen]
end
end Falconer
