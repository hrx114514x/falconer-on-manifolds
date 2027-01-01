import Falconer.ActualIntrinsicNamedHighA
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
def ActualNamedAHighRule (n j : ℕ)
    (ε d₀ Cinv Cgeom : ℝ)
    (N : ℕ) (e : Fin N→E) (T : Fin N→EuclideanSpace ℝ (Fin n)→ₗᵢ[ℝ] E)
    (S : Fin N→ℕ→Finset (ZoomInverseWord (EuclideanSpace ℝ (Fin n))))
    (η : Fin N→E→ℝ) (L : Fin N→(ℝ×EuclideanSpace ℝ (Fin n))≃L[ℝ] E)
    (Md : ℝ) (w₀ : FixedFrameMorseParameter E→E) (Φ : ℝ→E×E→ℝ)
    (D : FixedFrameMorseParameter E→ℝ)
    (Ptest : Set (ℝ×ℝ×E×E)) (K : Set (FixedFrameSegment E)) (Rloc : ℝ) : Prop :=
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
          ENNReal.ofReal (((Cinv*d₀^(-(n:ℝ)/2))*amp)^2*Qscale^(-Tloss)))

set_option maxHeartbeats 4000000 in
/-- A and B realized on precisely the same intrinsic phase data.
Both genuine original-law rule propositions are returned before
all cells and measures, with B on the compact A collar. -/
theorem actualIntrinsic_uniform_named_A_and_B
    (n j JB : ℕ) [Fact (Module.finrank ℝ E=n+2)] [Nontrivial E] [IsFiniteMeasure ((volume : Measure E).toSphere)]
    [HasContDiffBump (FixedFrameMorseParameter E × EuclideanSpace ℝ (Fin (n+1)))]
    [HasContDiffBump (ShellAngularParameter E (EuclideanSpace ℝ (Fin (n+1))) × ShellPairSpace E)]
    {G : E→E→L[ℝ] E} {U : Set E}
    {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace E M]
    [IsManifold 𝓘(ℝ,E) 1 M] {z : M} {Q : M→E→ℝ} {scale : ℝ}
    (hs : 0<scale) (hUchart : U⊆(chartAt E z).target)
    (hpull : ∀ u∈U, ∀ v:E, ⟪G u v,v⟫_ℝ=scale^2*Q ((chartAt E z).symm u)
      (mfderivWithin 𝓘(ℝ,E) 𝓘(ℝ,E) (extChartAt 𝓘(ℝ,E) z).symm
        (range (𝓘(ℝ,E))) u v))
    (hU : IsOpen U) (hG : ContDiffOn ℝ ∞ G U)
    (hp : ∀ x∈U, ∀ v≠0, 0<⟪G x v,v⟫_ℝ)
    (hsym : ∀ x∈U, ∀ v w, ⟪G x v,w⟫_ℝ=⟪G x w,v⟫_ℝ)
    (h0 : (0:E)∈U) (hG0 : G 0=ContinuousLinearMap.id ℝ E)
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
    let D := actualIntrinsicZoomDistance Q scale z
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
            sInf ((fun path : IntrinsicPiecewisePath Q ((chartAt E z).symm x) ((chartAt E z).symm y) =>
              scale * path.length) '' univ)=|Φraw (w,y)-Φraw (w,x)|) ∧
          (∀ x∈closedBall (0:E) (a/80), ∀ y∈closedBall (0:E) (a/80),
            let d := sInf ((fun path : IntrinsicPiecewisePath Q ((chartAt E z).symm x) ((chartAt E z).symm y) =>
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
    actualIntrinsic_uniform_named_high_A (n+1) j hs hUchart hpull hU hG hp hsym h0 hG0
      hC hC₀ hO hOC hSphere hnz hK hends hunit hPtest hRloc hγ hSep
  refine ⟨ε,hε,d₀,hd₀,hd₀₁,Cinv,hCinv,Cgeom,hCgeom,N,e,T,S,η,L,Md,w₀,Φ,Ψ,
    hMd,hw₀,he,hη,hL,hsupp,hcut,hΨ,hflat,hinv,hodd,hRoot,hClass,hphys,?_,?_⟩
  · exact HA
  · exact actualB_canonical_named_on_A_collar n JB hO hSphere hε hΨ hflat hinv
end
end Falconer
