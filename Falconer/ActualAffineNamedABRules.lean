import Falconer.ActualIntrinsicNamedABRules
import Falconer.ActualAffineNamedHighA
import Falconer.ActualBCanonicalOnACollar
open Set Metric MeasureTheory Filter ChartedSpace
open scoped ContDiff InnerProductSpace BigOperators ENNReal Topology Manifold
namespace Falconer
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [FiniteDimensional ℝ E] [HasContDiffBump E] [MeasurableSpace E] [BorelSpace E]
  [HasContDiffBump (FixedFrameMorseParameter E)]
  [MeasurableSpace (ShellPairSpace E)] [BorelSpace (ShellPairSpace E)]
/-- The already proved named actual A rule, as a reusable proposition
on its exact finite inverse-word, phase and stationary-angle data. -/
theorem actualAffineIntrinsic_uniform_named_A_and_B
    (n j JB : ℕ) [Fact (Module.finrank ℝ E=n+2)] [Nontrivial E] [IsFiniteMeasure ((volume : Measure E).toSphere)]
    [HasContDiffBump (FixedFrameMorseParameter E × EuclideanSpace ℝ (Fin (n+1)))]
    [HasContDiffBump (ShellAngularParameter E (EuclideanSpace ℝ (Fin (n+1))) × ShellPairSpace E)]
    {Gorig : E→E→L[ℝ] E} {U : Set E}
    {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace E M]
    [IsManifold 𝓘(ℝ,E) 1 M] {z : M} {Q : M→E→ℝ} {scale : ℝ}
    (o:E) (Lnorm:E≃L[ℝ] E) (hs : 0<scale) (hUchart : (fun u:E=>o+Lnorm u) '' U⊆(chartAt E z).target)
    (hGorig : ContinuousOn Gorig ((fun u:E=>o+Lnorm u) '' U))
    (hpull : ∀ u∈(fun u:E=>o+Lnorm u) '' U, ∀ v:E, ⟪Gorig u v,v⟫_ℝ=scale^2*Q ((chartAt E z).symm u)
      (mfderivWithin 𝓘(ℝ,E) 𝓘(ℝ,E) (extChartAt 𝓘(ℝ,E) z).symm
        (range (𝓘(ℝ,E))) u v))
    (hU : IsOpen U) (hG : ContDiffOn ℝ ∞ (actualMetricAffinePullback Gorig o Lnorm) U)
    (hp : ∀ x∈U, ∀ v≠0, 0<⟪actualMetricAffinePullback Gorig o Lnorm x v,v⟫_ℝ)
    (hsym : ∀ x∈U, ∀ v w, ⟪actualMetricAffinePullback Gorig o Lnorm x v,w⟫_ℝ=⟪actualMetricAffinePullback Gorig o Lnorm x w,v⟫_ℝ)
    (h0 : (0:E)∈U) (hG0 : actualMetricAffinePullback Gorig o Lnorm 0=ContinuousLinearMap.id ℝ E)
    {C O : Set E} (hC : IsCompact C) (hC₀ : ∀ q∈C, q≠0)
    (hO : IsOpen O) (hOC : O⊆C) (hSphere : ∀ w:E, ‖w‖=1 → w∈O)
    (hnz : ∃ x:E, ‖x‖≠0)
    {K : Set (FixedFrameSegment E)} (hK : IsCompact K)
    (hends : ∀ p∈K, p.1∈closedBall (0:E) (1/80) ∧
      p.1+p.2.1 • p.2.2∈closedBall (0:E) (1/80))
    (hunit : ∀ p∈K, ‖p.2.2‖=1)
    {Ptest : Set (ℝ×ℝ×E×E)} (hPtest : IsCompact Ptest)
    {Rloc γ : ℝ} (hRloc : 0≤Rloc) (hγ : 0<γ)
    (hSep : ∀ p∈Ptest, 2*Rloc+γ≤‖p.2.2.2‖) :
    let V := EuclideanSpace ℝ (Fin (n+1))
    let D := actualAffineIntrinsicZoomDistance Q scale z o Lnorm
    ∃ ε>0, ∃ d₀>0, d₀≤1 ∧ ∃ Cinv≥(0:ℝ), ∃ Cgeom≥(0:ℝ),
      ∃ (N : ℕ) (e : Fin N→E) (T : Fin N→V→ₗᵢ[ℝ] E)
        (S : Fin N→ℕ→Finset (ZoomInverseWord V))
        (η : Fin N→E→ℝ) (L : Fin N→(ℝ×V)≃L[ℝ] E)
        (Md : ℝ) (w₀ : FixedFrameMorseParameter E→E) (Φ : ℝ→E×E→ℝ) (Ψ : ℝ×(E×E)→ℝ),
      0<Md ∧ Measurable w₀ ∧
      (∀ i, ‖e i‖=1 ∧ ∀ t, ⟪e i,T i t⟫_ℝ=0) ∧
      (∀ i, ContDiff ℝ ∞ (η i) ∧ HasCompactSupport (η i)) ∧
      (∀ i t z, L i (t,z)=t • e i+T i z) ∧
      (∀ i, tsupport (η i)⊆{w | 0<((L i).symm w).1}) ∧
      (∀ i θ, θ∈closedBall (0:V) Md → η i (gnomonicChart (e i) (T i) θ)=1) ∧
      ContDiffOn ℝ ∞ Ψ (Ioo (-ε) ε ×ˢ (O×ˢball (0:E) (1/4))) ∧
      (∀ w∈O, ∀ x∈ball (0:E) (1/4), Ψ (0,(w,x))=⟪x,radialNormalize w⟫_ℝ) ∧
      (∀ a∈Ioo (-ε) ε, ∀ w₁∈O, ∀ w₂∈O, ∀ x∈ball (0:E) (1/4),
        radialNormalize w₁=radialNormalize w₂ → Ψ (a,(w₁,x))=Ψ (a,(w₂,x))) ∧
      (∀ a∈Ioo (-ε) ε, ∀ w∈O, -w∈O → ∀ x∈ball (0:E) (1/4),
        Ψ (a,(-w,x))= -Ψ (a,(w,x))) ∧
      (∀ f∈Icc (-(ε/2)) (ε/2)×ˢK,
        ‖w₀ f‖=1 ∧ zoomAngularGradient Ψ f.1 ((w₀ f,f.2.1),f.2.2)=0 ∧ 0<zoomInversePhase Ψ f (w₀ f)) ∧
      (∀ f∈Icc (-(ε/2)) (ε/2)×ˢK, ∀ w:E, ‖w‖=1 →
        (zoomAngularGradient Ψ f.1 ((w,f.2.1),f.2.2)=0 ↔ w=w₀ f ∨ w= -w₀ f)) ∧

      (∀ a∈Ioo 0 ε, Measurable (Φ a) ∧
        ∃ Φraw : E×E→ℝ, EqOn (Φ a) Φraw (O×ˢball (0:E) (9*(a/80))) ∧
          ContDiffOn ℝ ∞ Φraw (O×ˢball (0:E) (9*(a/80))) ∧
          (∀ w x, w∈O → x∈ball (0:E) (9*(a/80)) → Φraw (w,x)=a*Ψ (a,(w,a⁻¹ • x))) ∧
          (∀ w w' x, w∈O → w'∈O → x∈ball (0:E) (9*(a/80)) →
            radialNormalize w'=radialNormalize w → Φraw (w',x)=Φraw (w,x)) ∧
          (∀ w x, w∈O → -w∈O → x∈ball (0:E) (9*(a/80)) → Φraw (-w,x)= -Φraw (w,x)) ∧
          (∀ w∈O, ‖w‖=1 → ∀ x∈closedBall (0:E) (a/80), ∀ y∈closedBall (0:E) (a/80),
            fderiv ℝ (fun u => Φraw (u,y)-Φraw (u,x)) w=0 →
            sInf ((fun path : IntrinsicPiecewisePath Q ((chartAt E z).symm (o+Lnorm x)) ((chartAt E z).symm (o+Lnorm y)) =>
              scale * path.length) '' univ)=|Φraw (w,y)-Φraw (w,x)|) ∧
          (∀ x∈closedBall (0:E) (a/80), ∀ y∈closedBall (0:E) (a/80),
            let d := sInf ((fun path : IntrinsicPiecewisePath Q ((chartAt E z).symm (o+Lnorm x)) ((chartAt E z).symm (o+Lnorm y)) =>
              scale * path.length) '' univ)
            let f := fun w => Φraw (w,y)-Φraw (w,x)
            ∃ w:E, ‖w‖=1 ∧ f w=d ∧ f (-w)= -d ∧ ∀ w:E, ‖w‖=1 → -d≤f w ∧ f w≤d) ∧
          (∀ f∈Icc (-(ε/2)) (ε/2)×ˢK, f.1=a → 0<f.2.2.1 →
            ‖w₀ f‖=1 ∧ Φraw (w₀ f,a • (f.2.1+f.2.2.1 • f.2.2.2))-
              Φraw (w₀ f,a • f.2.1)=D f)) ∧
      ActualNamedAHighRule (n+1) j ε d₀ Cinv Cgeom N e T S η L Md w₀ Φ D Ptest K Rloc ∧
        ∃ MB≥(0:ℝ), ∃ εB>0, ∃ CB≥(0:ℝ), ∃ Ccap≥(1:ℝ),
          ActualBRuleOnACollar n JB Ψ ε MB εB CB Ccap := by
  classical
  dsimp only
  obtain ⟨ε,hε,d₀,hd₀,hd₀₁,Cinv,hCinv,Cgeom,hCgeom,N,e,T,S,η,L,Md,w₀,Φ,Ψ,
    hMd,hw₀,he,hη,hL,hsupp,hcut,hΨ,hflat,hinv,hodd,hRoot,hClass,hphys,HA⟩ :=
    actualAffineIntrinsic_uniform_named_high_A (n+1) j o Lnorm hs hUchart hGorig hpull hU hG hp hsym h0 hG0
      hC hC₀ hO hOC hSphere hnz hK hends hunit hPtest hRloc hγ hSep
  refine ⟨ε,hε,d₀,hd₀,hd₀₁,Cinv,hCinv,Cgeom,hCgeom,N,e,T,S,η,L,Md,w₀,Φ,Ψ,
    hMd,hw₀,he,hη,hL,hsupp,hcut,hΨ,hflat,hinv,hodd,hRoot,hClass,hphys,?_,?_⟩
  · exact HA
  · exact actualB_canonical_named_on_A_collar n JB hO hSphere hε hΨ hflat hinv
end
end Falconer
