import Falconer.ActualAffinePhaseWitness
import Falconer.ActualAffineNamedABRules
open Set Metric MeasureTheory ChartedSpace
open scoped Manifold ContDiff InnerProductSpace
namespace Falconer
noncomputable section
variable {E M : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace M] [T2Space M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) 1 M]

/-- The genuine normalized intrinsic phase is selected once, while
the physical zoom a remains free to shrink after all actual outer
projection, parallel and A/B constants are selected. Both the smooth
local physical phase and its measurable global extension use the same
Ψ and actual positive stationary direction, with exact path extrema. -/
structure ActualAffineOuterPhaseFamily (Q : M→E→ℝ) (scale : ℝ) (z : M) (o:E) (L:E≃L[ℝ] E)
    (ε : ℝ) (O : Set E) (Ψ : ℝ×(E×E)→ℝ) (w₀ : FixedFrameMorseParameter E→E) (Φ : ℝ→E×E→ℝ) : Prop where
  radius_pos : 0<ε
  open_angle : IsOpen O
  sphere_angle : ∀ q:E,‖q‖=1→q∈O
  smooth_normalized : ContDiffOn ℝ ∞ Ψ (Ioo (-ε) ε×ˢ(O×ˢball (0:E) (1/4)))
  flat_normalized : ∀ q∈O,∀ x∈ball (0:E) (1/4),Ψ (0,(q,x))=⟪x,radialNormalize q⟫_ℝ
  radial_normalized : ∀ a∈Ioo (-ε) ε,∀ q₁∈O,∀ q₂∈O,∀ x∈ball (0:E) (1/4),
    radialNormalize q₁=radialNormalize q₂→Ψ (a,(q₁,x))=Ψ (a,(q₂,x))
  odd_normalized : ∀ a∈Ioo (-ε) ε,∀ q∈O,-q∈O→∀ x∈ball (0:E) (1/4),
    Ψ (a,(-q,x))= -Ψ (a,(q,x))
  measurable_angle : Measurable w₀
  actual_at_scale : ∀ a:ℝ,0<a→a≤ε/2→∃ Φraw : E×E→ℝ,
    ActualAffinePhaseWitness Q scale z o L ε a O Φraw w₀ ∧ Measurable (Φ a) ∧
    EqOn (Φ a) Φraw (O×ˢball (0:E) (9*(a/80))) ∧
    (∀ w x,w∈O→x∈ball (0:E) (9*(a/80))→Φraw (w,x)=a*Ψ (a,(w,a⁻¹ • x))) ∧
    (∀ w w' x,w∈O→w'∈O→x∈ball (0:E) (9*(a/80))→
        radialNormalize w'=radialNormalize w→Φraw (w',x)=Φraw (w,x)) ∧
    (∀ w x,w∈O→-w∈O→x∈ball (0:E) (9*(a/80))→Φraw (-w,x)= -Φraw (w,x))

theorem exists_actual_affine_named_outer_phase_family
    [HasContDiffBump E] [HasContDiffBump (FixedFrameMorseParameter E)]
    [MeasurableSpace (ShellPairSpace E)] [BorelSpace (ShellPairSpace E)] (n j JB : ℕ) [Fact (Module.finrank ℝ E=n+2)] [Nontrivial E] [IsFiniteMeasure ((volume : Measure E).toSphere)]
    [HasContDiffBump (FixedFrameMorseParameter E × EuclideanSpace ℝ (Fin (n+1)))]
    [HasContDiffBump (ShellAngularParameter E (EuclideanSpace ℝ (Fin (n+1))) × ShellPairSpace E)]
    {Gorig : E→E→L[ℝ] E} {U : Set E}
    {z : M} {Q : M→E→ℝ} {scale : ℝ}
    (o:E) (Lnorm:E≃L[ℝ] E) (hs : 0<scale) (hUchart : (fun u:E=>o+Lnorm u) '' U⊆(chartAt E z).target)
    (hGorig : ContinuousOn Gorig ((fun u:E=>o+Lnorm u) '' U))
    (hpull : ∀ u∈(fun u:E=>o+Lnorm u) '' U, ∀ v:E, ⟪Gorig u v,v⟫_ℝ=scale^2*Q ((chartAt E z).symm u)
      (mfderivWithin 𝓘(ℝ,E) 𝓘(ℝ,E) (extChartAt 𝓘(ℝ,E) z).symm
        (range (𝓘(ℝ,E))) u v))
    (hU : IsOpen U) (hG : ContDiffOn ℝ ∞ (actualMetricAffinePullback Gorig o Lnorm) U)
    (hp : ∀ x∈U, ∀ v≠0, 0<⟪actualMetricAffinePullback Gorig o Lnorm x v,v⟫_ℝ)
    (hsym : ∀ x∈U, ∀ v w, ⟪actualMetricAffinePullback Gorig o Lnorm x v,w⟫_ℝ=⟪actualMetricAffinePullback Gorig o Lnorm x w,v⟫_ℝ)
    (h0 : (0:E)∈U) (hG0 : actualMetricAffinePullback Gorig o Lnorm 0=ContinuousLinearMap.id ℝ E)
    (hnz : ∃ x:E,‖x‖≠0)
    {Ptest : Set (ℝ×ℝ×E×E)} (hPtest : IsCompact Ptest)
    {Rloc γ : ℝ} (hRloc : 0≤Rloc) (hγ : 0<γ)
    (hSep : ∀ p∈Ptest, 2*Rloc+γ≤‖p.2.2.2‖) :
    let V := EuclideanSpace ℝ (Fin (n+1))
    let D := actualAffineIntrinsicZoomDistance Q scale z o Lnorm
    let K := retainedCompactSegments (closedBall (0:E) (1/80)) (2*(1/80:ℝ))
    ∃ ε>0, ∃ d₀>0, d₀≤1 ∧ ∃ Cinv≥(0:ℝ), ∃ Cgeom≥(0:ℝ),
      ∃ (N : ℕ) (e : Fin N→E) (T : Fin N→V→ₗᵢ[ℝ] E)
        (S : Fin N→ℕ→Finset (ZoomInverseWord V))
        (η : Fin N→E→ℝ) (L : Fin N→(ℝ×V)≃L[ℝ] E)
        (Md : ℝ) (w₀ : FixedFrameMorseParameter E→E) (Φ : ℝ→E×E→ℝ) (Ψ : ℝ×(E×E)→ℝ) (O:Set E),
      0<Md ∧
      (∀ i,‖e i‖=1 ∧ ∀ t,⟪e i,T i t⟫_ℝ=0) ∧
      (∀ i,ContDiff ℝ ∞ (η i) ∧ HasCompactSupport (η i)) ∧
      (∀ i t z,L i (t,z)=t • e i+T i z) ∧
      (∀ i,tsupport (η i)⊆{w | 0<((L i).symm w).1}) ∧
      (∀ i θ,θ∈closedBall (0:V) Md → η i (gnomonicChart (e i) (T i) θ)=1) ∧
      ActualAffineOuterPhaseFamily Q scale z o Lnorm ε O Ψ w₀ Φ ∧
      ActualNamedAHighRule (n+1) j ε d₀ Cinv Cgeom N e T S η L Md w₀ Φ D Ptest K Rloc ∧
      ∃ MB≥(0:ℝ),∃ εB>0,∃ CB≥(0:ℝ),∃ Ccap≥(1:ℝ),
        ActualBRuleOnACollar n JB Ψ ε MB εB CB Ccap := by
  classical
  dsimp only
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
  obtain ⟨ε,hε,d₀,hd₀,hd₀₁,Cinv,hCinv,Cgeom,hCgeom,N,e,T,S,η,L,Md,w₀,Φ,Ψ,
    hMd,hw₀,he,hη,hL,hsupp,hcut,hΨ,hflat,hinv,hodd,hRoot,hClass,hphys,HA,HB⟩ :=
    actualAffineIntrinsic_uniform_named_A_and_B n j JB o Lnorm hs hUchart hGorig hpull hU hG hp hsym h0 hG0
      hC hC₀ hO hOC hSphere hnz hK hends hunit hPtest hRloc hγ hSep
  refine ⟨ε,hε,d₀,hd₀,hd₀₁,Cinv,hCinv,Cgeom,hCgeom,N,e,T,S,η,L,Md,w₀,Φ,Ψ,O,
    hMd,he,hη,hL,hsupp,hcut,?_,HA,HB⟩
  refine ⟨hε,hO,hSphere,hΨ,hflat,hinv,hodd,hw₀,?_⟩
  intro a ha haε
  obtain ⟨hΦm,Φraw,hEq,hΦ,hscale,hΦinv,hΦodd,hcrit,hExt,hTouch⟩ := hphys a ⟨ha,by linarith⟩
  have hWitness : ActualAffinePhaseWitness Q scale z o Lnorm ε a O Φraw w₀ :=
    ⟨ha,haε,hO,hSphere,hΦ,hw₀,⟨Ψ,hΨ,hflat,hscale,hRoot,hClass⟩,hcrit,hExt,hTouch⟩
  exact ⟨Φraw,hWitness,hΦm,hEq,hscale,hΦinv,hΦodd⟩
end
end Falconer
