import Falconer.ActualAffineSphereShellA
import Falconer.ActualShellAHighNormalized

open Set Metric MeasureTheory Filter ChartedSpace
open scoped ContDiff InnerProductSpace BigOperators ENNReal Topology Manifold
namespace Falconer
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [FiniteDimensional ℝ E] [HasContDiffBump E] [MeasurableSpace E] [BorelSpace E]
  [HasContDiffBump (FixedFrameMorseParameter E)]
  [MeasurableSpace (ShellPairSpace E)] [BorelSpace (ShellPairSpace E)]

set_option maxHeartbeats 4000000 in
/-- Actual local high A on the exact original model laws, with B's
unit-amplitude named state replacing the raw two-sphere premise.
The radial divisor cancels exactly, retaining only fixed amplitude
normalization and geometric constants. -/
theorem actualAffineIntrinsic_uniform_named_high_A
    (n j : ℕ) [Fact (Module.finrank ℝ E=n+1)]
    [HasContDiffBump (FixedFrameMorseParameter E × EuclideanSpace ℝ (Fin n))]
    [HasContDiffBump (ShellAngularParameter E (EuclideanSpace ℝ (Fin n)) × ShellPairSpace E)]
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
    let V := EuclideanSpace ℝ (Fin n)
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
      ∀ p∈Ptest, 0<p.1 → p.1≤ε/2 → 0<p.2.1 →
        (∀ u∈closedBall (0:E) Rloc, ∀ v∈closedBall (0:E) Rloc, (shellCellFrame p (u,v)).2∈K) →
      ∀ (ρ κ : Measure E) [IsFiniteMeasure ρ] [IsFiniteMeasure κ]
        (X Y : Set E) {M₁ M₂ : ℝ}, 0<M₁ → 0<M₂ →
      let μ := shellModelMeasure ρ X M₁
      let ν := shellModelMeasure κ Y M₂
      (∀ᵐ u ∂μ, u∈closedBall (0:E) Rloc) → (∀ᵐ v ∂ν, v∈closedBall (0:E) Rloc) →
      ∀ (a₁ a₂ : E×E→ℂ), Measurable a₁ → Measurable a₂ →
      (∀ x, ContDiff ℝ ∞ (fun w => a₁ (x,w))) → (∀ x, ContDiff ℝ ∞ (fun w => a₂ (x,w))) →
      ∀ {R W a b Qscale q δ Kpow Loss Tloss : ℝ},
      0<R → 1≤W → 0≤a → 0≤b → 1≤Qscale → 0≤q → q≤1 → q≤Qscale^(-δ) →
      W^2/((R/2)*(p.1*p.2.1)*d₀)≤q →
      Kpow+(Loss+Tloss)/2≤δ*(j+1:ℕ) → W^(n+2)≤Qscale^Kpow →
      (p.1*p.2.1)*(volume.restrict (Icc (R/2) (2*R))).real univ*((μ.real univ)*(ν.real univ))^2≤Qscale^Loss →
      (∀ x w, ‖w‖=1 → ∀ k≤4*(j+1)+(n+1), ‖iteratedFDeriv ℝ k (fun v => a₁ (x,v)) w‖≤a*W^k) →
      (∀ x w, ‖w‖=1 → ∀ k≤4*(j+1)+(n+1), ‖iteratedFDeriv ℝ k (fun v => a₂ (x,v)) w‖≤b*W^k) →
      ∀ {A B : ℝ}, 0<A → 0<B → ∀ Cnamed : ℝ≥0∞,
      (∀ i : ShellWordTag S (j+1), ∀ ξ : ShellPairSpace E,
        let spl := (endpointWordSplits i.2.2.1.1.toList)[i.2.2.2]
        let b₁ := shellActualSphereLift (η i.1) (L i.1) (e i.1) (T i.1) spl.1 a₁ W
        let b₂ := shellActualSphereLift (η i.1) (L i.1) (e i.1) (T i.1) spl.2 a₂ W
        shellNamedH ρ κ X Y M₁ M₂
          (fun z => Φ p.1 (z.1,p.1 • (p.2.2.1+p.2.1 • z.2)))
          (fun z => Φ p.1 (z.1,p.1 • (p.2.2.1+p.2.1 • (p.2.2.2+z.2))))
          (fun z=>A⁻¹ • shellGraphCarrier shellEmbedLeft ξ b₁ z)
          (fun z=>B⁻¹ • shellGraphCarrier shellEmbedRight (-ξ) b₂ z) (n+1) ((p.1*p.2.1)⁻¹) R≤Cnamed) →
      let P := (p.1*p.2.1)⁻¹
      let amp := (2:ℝ)^(4*(j+1)+(n+1))*a*b
      let sym := fun x : E×E => a₁ (x.1,w₀ (shellCellFrame p x))*star (a₂ (x.2,w₀ (shellCellFrame p x)))
      ENNReal.ofReal P⁻¹*(∫⁻ r in Icc (R/2) (2*R),
        ‖shellPhysicalTargetAggregate μ ν (fun x => D (shellCellFrame p x)) sym n P r‖ₑ^2) ≤
        2*(ENNReal.ofReal ((2:ℝ)^n)*
          (2*((Fintype.card (ShellWordTag S (j+1)):ℝ≥0∞)^2*
            ((separationMeasure (V:=ShellPairSpace E) univ)^2*((ENNReal.ofReal Cgeom)^2*((shellGnomonicEnergyCost (Module.finrank ℝ E) Md)^2*((ENNReal.ofReal (A*B))^2*Cnamed))))))+
          ENNReal.ofReal (((Cinv*d₀^(-(n:ℝ)/2))*amp)^2*Qscale^(-Tloss))) := by
  classical
  dsimp only
  obtain ⟨ε,hε,d₀,hd₀,hd₀₁,Cinv,hCinv,Cgeom,hCgeom,N,e,T,S,η,L,Md,w₀,Φ,Ψ,
    hMd,hw₀,he,hη,hL,hsupp,hcut,hΨ,hflat,hinv,hodd,hRoot,hClass,hphys,HA⟩ :=
    actualAffineIntrinsic_uniform_sphere_shell_A n j o Lnorm hs hUchart hGorig hpull hU hG hp hsym h0 hG0
      hC hC₀ hO hOC hSphere hnz hK hends hunit hPtest hRloc hγ hSep
  refine ⟨ε,hε,d₀,hd₀,hd₀₁,Cinv,hCinv,Cgeom,hCgeom,N,e,T,S,η,L,Md,w₀,Φ,Ψ,
    hMd,hw₀,he,hη,hL,hsupp,hcut,hΨ,hflat,hinv,hodd,hRoot,hClass,hphys,?_⟩
  intro p hpTest hp₁ hpε hp₂ hKp ρ κ instρ instκ X Y M₁ M₂ hM₁ hM₂
  intro hμ hν a₁ a₂ ha₁ ha₂ hs₁ hs₂ R W a b Qscale q δ Kpow Loss Tloss hR hW ha hb hQ hq hq₁ hqcontract
    hcontract hbudget hWpow hLoss hj₁ hj₂ A B hA hB Cnamed hH
  let μ := shellModelMeasure ρ X M₁
  let ν := shellModelMeasure κ Y M₂
  letI : IsFiniteMeasure μ := shellModelMeasure_finite ρ X M₁
  letI : IsFiniteMeasure ν := shellModelMeasure_finite κ Y M₂
  let P := (p.1*p.2.1)⁻¹
  have hP : 0<P := by dsimp [P]; positivity
  let Cangle := ((ENNReal.ofReal (A*B))^2*Cnamed)/ENNReal.ofReal ((R/P)^(n+1)/R)
  have hangle (i : ShellWordTag S (j+1)) (ξ : ShellPairSpace E) :
      let spl := (endpointWordSplits i.2.2.1.1.toList)[i.2.2.2]
      let b₁ := shellActualSphereLift (η i.1) (L i.1) (e i.1) (T i.1) spl.1 a₁ W
      let b₂ := shellActualSphereLift (η i.1) (L i.1) (e i.1) (T i.1) spl.2 a₂ W
      (∫⁻ r, (∫⁻ w, ‖modulatedEmbeddedEndpoint μ shellEmbedLeft
        (shellCellSphereSignedMask b₁ (shellCellSpherePhase₁ p (Φ p.1))) r ξ w‖ₑ^2 ∂(volume : Measure E).toSphere) *
        (∫⁻ w, ‖modulatedEmbeddedEndpoint ν shellEmbedRight
          (shellCellSphereSignedMask b₂ (shellCellSpherePhase₂ p (Φ p.1))) r (-ξ) w‖ₑ^2 ∂(volume : Measure E).toSphere)
      ∂(volume.withDensity (fun r => ENNReal.ofReal (graphShellBump (r/R))))) ≤ Cangle := by
    try dsimp only
    exact shellActualA_raw_of_normalized_named_bound p (Φ p.1) ρ κ X Y hM₁ hM₂
      shellEmbedLeft shellEmbedRight ξ _ _ (n+1) hP hR hA hB Cnamed (hH i ξ)
  have H := HA p hpTest hp₁ hpε hp₂ hKp μ ν hμ hν a₁ a₂ ha₁ ha₂ hs₁ hs₂
    hR hW ha hb hQ hq hq₁ hqcontract hcontract hbudget hWpow hLoss hj₁ hj₂ graphShellBump
    graphShellBump_properties.1.continuous.measurable
    (fun r hr=>le_of_eq (graphShellBump_properties.2.2.1 r hr).symm) Cangle hangle
  try dsimp only at H ⊢
  dsimp only [Cangle] at H
  rw [shellActualA_named_coeff_cancel n hR hP] at H
  exact H

end
end Falconer
