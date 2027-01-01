import Falconer.ActualShellSpherePhysical
import Falconer.ActualShellCellRemainder
import Falconer.ActualShellIntrinsicGeometry
import Falconer.ActualAffineSamePhaseExtrema
import Falconer.ActualAffineIntrinsicInversePartition
import Falconer.ActualShellSamePhase

open Set Metric MeasureTheory Filter ChartedSpace
open scoped ContDiff InnerProductSpace BigOperators ENNReal Topology Manifold
namespace Falconer
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [FiniteDimensional ℝ E] [HasContDiffBump E] [MeasurableSpace E] [BorelSpace E]
  [HasContDiffBump (FixedFrameMorseParameter E)]
  [MeasurableSpace (ShellPairSpace E)] [BorelSpace (ShellPairSpace E)]

set_option maxHeartbeats 2000000 in
/-- Actual (A), for a compact family of separated physical cells in
the genuine intrinsic zoom collar. The finite angular inverse
expansion, Borel phase, stationary direction, angular lifts and all
constants are chosen before the cells, measures and masks. The
independent-angle energy is on the ambient unit sphere, and the
residual is obtained from the intrinsic inverse expansion rather
than assumed as a separate pair error. -/
theorem actualAffineIntrinsic_uniform_sphere_shell_A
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
      ∀ (μ ν : Measure E) [IsFiniteMeasure μ] [IsFiniteMeasure ν],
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
      ∀ (Ψrad : ℝ→ℝ), Measurable Ψrad → (∀ r∈Icc (1/2:ℝ) 2, 1≤Ψrad r) →
      ∀ Cangle : ℝ≥0∞,
      (∀ i : ShellWordTag S (j+1), ∀ ξ : ShellPairSpace E,
        let spl := (endpointWordSplits i.2.2.1.1.toList)[i.2.2.2]
        let b₁ := shellActualSphereLift (η i.1) (L i.1) (e i.1) (T i.1) spl.1 a₁ W
        let b₂ := shellActualSphereLift (η i.1) (L i.1) (e i.1) (T i.1) spl.2 a₂ W
        (∫⁻ r, (∫⁻ w, ‖modulatedEmbeddedEndpoint μ shellEmbedLeft
          (shellCellSphereSignedMask b₁ (shellCellSpherePhase₁ p (Φ p.1))) r ξ w‖ₑ^2 ∂(volume : Measure E).toSphere) *
          (∫⁻ w, ‖modulatedEmbeddedEndpoint ν shellEmbedRight
          (shellCellSphereSignedMask b₂ (shellCellSpherePhase₂ p (Φ p.1))) r (-ξ) w‖ₑ^2 ∂(volume : Measure E).toSphere)
        ∂(volume.withDensity (fun r => ENNReal.ofReal (Ψrad (r/R))))) ≤ Cangle) →
      let P := (p.1*p.2.1)⁻¹
      let amp := (2:ℝ)^(4*(j+1)+(n+1))*a*b
      let sym := fun x : E×E => a₁ (x.1,w₀ (shellCellFrame p x))*star (a₂ (x.2,w₀ (shellCellFrame p x)))
      ENNReal.ofReal P⁻¹*(∫⁻ r in Icc (R/2) (2*R),
        ‖shellPhysicalTargetAggregate μ ν (fun x => D (shellCellFrame p x)) sym n P r‖ₑ^2) ≤
        2*(ENNReal.ofReal ((2:ℝ)^n*((R/P)^(n+1)/R))*
          (2*((Fintype.card (ShellWordTag S (j+1)):ℝ≥0∞)^2*
            ((separationMeasure (V:=ShellPairSpace E) univ)^2*((ENNReal.ofReal Cgeom)^2*((shellGnomonicEnergyCost (Module.finrank ℝ E) Md)^2*Cangle)))))+
          ENNReal.ofReal (((Cinv*d₀^(-(n:ℝ)/2))*amp)^2*Qscale^(-Tloss))) := by
  classical
  dsimp only
  let V := EuclideanSpace ℝ (Fin n)
  let Dist := actualAffineIntrinsicZoomDistance Q scale z o Lnorm
  obtain ⟨ε,hε,Ψ,N,eχ,e,T,b,A,S,g,w₀,h,HΨ,Hflat,Hinv,Hodd,Hframe,Hwm,Hwc,Hhc,Hroot,Hclass,Hheight,Hsmooth,Hχ,Hcommon,Hcollar,Hout,Hg,HS,Hphys,Cinv,hCinv,HB⟩ :=
    actual_affine_intrinsic_positive_inverse_partition n j o Lnorm hs hUchart hGorig hpull hU hG hp hsym h0 hG0 hC hC₀ hO hOC hSphere hnz hK hends hunit
  -- Compact genuine angular support and the true compact cell test.
  obtain ⟨l,hl,Lheight,hLheight,Hheight'⟩ := Hheight
  let d₀ := min 1 (γ*l)
  have hd₀ : 0<d₀ := lt_min zero_lt_one (mul_pos hγ hl)
  have hd₁ : d₀≤1 := min_le_left _ _
  obtain ⟨Md,hMd,hAcut⟩ := actualShellPair_uniform_angular_support A (fun i => (Hsmooth i).2.2.2)
  obtain ⟨J,hJ,hJmem,hJγ,hJsep⟩ := actualShellPair_compact_test (V:=V) hPtest (M:=Md) hRloc hγ hSep
  choose Uframe hUframe hχcollar hheightSmooth hheightPos using Hcollar
  let hi := fun i => zoomInverseHeight Ψ (e i) (T i) (b i)
  have hd : Module.finrank ℝ E=Module.finrank ℝ V+1 := by simp [V,Fact.out (p:=Module.finrank ℝ E=n+1)]
  obtain ⟨η,L,hη,hη1,hL,hsupp,Cgeom,hCgeom,Henergy⟩ :=
    actualShell_global_cell_sphere_energy (j:=j+1) Ψ e T Hframe hd A S g eχ hi Uframe hUframe hheightSmooth hheightPos
      hχcollar (fun i => (Hsmooth i).2.2.1) Hout (fun i t w => (Hg i t w).1) Md hMd.le hAcut hJ hJsep
  let Φ : ℝ→E×E→ℝ := fun a => (O×ˢball (0:E) (9*(a/80))).piecewise
    (fun w => a*Ψ (a,(w.1,a⁻¹ • w.2))) (fun _ => 0)
  have Hphase (a : ℝ) (ha : a∈Ioo 0 ε) :
      Measurable (Φ a) ∧ ∃ Φraw : E×E→ℝ,
        EqOn (Φ a) Φraw (O×ˢball (0:E) (9*(a/80))) ∧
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
            Φraw (w₀ f,a • f.2.1)=Dist f) ∧
        (∀ p∈Icc (-(ε/2)) (ε/2)×ˢK, p.1=a → Dist p=a*|p.2.2.1| * h p ∧
          ∀ w∈O, Φraw (w,a • (p.2.1+p.2.2.1 • p.2.2.2))-Φraw (w,a • p.2.1) =
            (a*p.2.2.1)*zoomInversePhase Ψ p w) := by
    obtain ⟨Φraw,hΦraw,hEq,hInv,hOdd,hCrit,H⟩ := Hphys a ha
    have heq : EqOn (Φ a) Φraw (O×ˢball (0:E) (9*(a/80))) := by
      intro w hw
      change (O×ˢball (0:E) (9*(a/80))).piecewise (fun w => a*Ψ (a,(w.1,a⁻¹ • w.2))) (fun _ => 0) w=_
      rw [piecewise_eq_of_mem _ _ _ hw, hEq _ _ hw.1 hw.2]
    have heq0 : EqOn (fun w:E×E => a*Ψ (a,(w.1,a⁻¹ • w.2))) Φraw (O×ˢball (0:E) (9*(a/80))) :=
      fun w hw => (hEq _ _ hw.1 hw.2).symm
    have hm : Measurable (Φ a) := (hΦraw.continuousOn.congr heq0).measurable_piecewise continuousOn_const
      (hO.prod isOpen_ball).measurableSet
    refine ⟨hm,Φraw,heq,hΦraw,hEq,hInv,hOdd,hCrit,actualAffineIntrinsic_same_phase_signed_extrema z Q scale o Lnorm hO hOC hC₀ hSphere hnz
      (div_pos ha.1 (by norm_num) : 0<a/80) Φraw hΦraw hInv hOdd hCrit,?_,H⟩
    intro f hf hfa hsf
    have Hf := Hroot f hf
    refine ⟨Hf.1,?_⟩
    rw [(H f hf hfa).2 _ (hSphere _ Hf.1),Hf.2.2.1]
    change a * f.2.2.1 * h f = actualAffineIntrinsicZoomDistance Q scale z o Lnorm f
    rw [(H f hf hfa).1,abs_of_pos hsf]
  refine ⟨ε,hε,d₀,hd₀,hd₁,Cinv,hCinv,Cgeom,hCgeom,N,e,T,S,η,L,Md,w₀,Φ,Ψ,hMd,Hwm,Hframe,hη,hL,hsupp,hη1,HΨ,Hflat,Hinv,Hodd,?_,Hclass,?_,?_⟩
  · intro f hf
    have Hf := Hroot f hf
    exact ⟨Hf.1,Hf.2.1,by rw [Hf.2.2.1]; exact Hf.2.2.2⟩
  · intro a ha
    obtain ⟨hm,Φraw,heq,hΦraw,hEq,hInv,hOdd,hCrit,Hex,Htouch,_⟩ := Hphase a ha
    exact ⟨hm,Φraw,heq,hΦraw,hEq,hInv,hOdd,hCrit,Hex,Htouch⟩
  intro p hpTest ha hpε hb hKp μ ν instμ instν hμ hν a₁ a₂ ha₁ ha₂ hs₁ hs₂ R W a b' Qscale q δ Kpow Loss Tloss hR hW hA₁ hA₂ hQ hq hq₁ hqcontract hcontract hbudget hWpow hLoss hj₁ hj₂ Ψrad hΨrad hΨone Cangle hH
  let Cparam := Icc (-(ε/2)) (ε/2)×ˢK
  let Bcell := closedBall (0:E) Rloc
  have hCparam : IsCompact Cparam := isCompact_Icc.prod hK
  have hCp (u : E) (hu : u∈Bcell) (v : E) (hv : v∈Bcell) : shellCellFrame p (u,v)∈Cparam := by
    have hfirst : (shellCellFrame p (u,v)).1=p.1 := by unfold shellCellFrame; rw [shellPairInput_embedding]; rfl
    exact ⟨by rw [hfirst]; exact ⟨by linarith,hpε⟩,hKp u hu v hv⟩
  have hsep (u : E) (hu : u∈Bcell) (v : E) (hv : v∈Bcell) :
      shellLocalDiff (shellPairInput p (shellEmbedLeft u+shellEmbedRight v))≠0 :=
    hJsep _ (hJmem p hpTest (0:V) (mem_closedBall_self hMd.le) u hu v hv)
  obtain ⟨D',hD'm,hD'⟩ := shellCell_distance_borel_extension p hCparam h Hhc
  have haε : p.1∈Ioo 0 ε := ⟨ha,by linarith⟩
  obtain ⟨hΦm,Φraw,hΦeq,hΦraw,_,_,_,_,_,_,Hraw⟩ := Hphase p.1 haε
  have hfirst (u v : E) : (shellCellFrame p (u,v)).1=p.1 := by unfold shellCellFrame; rw [shellPairInput_embedding]; rfl
  have hdist (u : E) (hu : u∈Bcell) (v : E) (hv : v∈Bcell) : D' (u,v)=Dist (shellCellFrame p (u,v)) := by
    rw [hD' _ (hCp u hu v hv), (Hraw _ (hCp u hu v hv) (hfirst u v)).1,hfirst]
  have hratio (u : E) (hu : u∈Bcell) (v : E) (hv : v∈Bcell) : d₀*(p.1*p.2.1)≤D' (u,v) := by
    have hγ' := hJγ _ (hJmem p hpTest (0:V) (mem_closedBall_self hMd.le) u hu v hv)
    have hγ'' : γ≤‖shellLocalDiff (shellPairInput p (shellEmbedLeft u+shellEmbedRight v))‖ := hγ'
    have hdif : 0<‖shellLocalDiff (shellPairInput p (shellEmbedLeft u+shellEmbedRight v))‖ := hγ.trans_le hγ''
    have hh := (Hheight' _ (hCp u hu v hv)).1
    have hDformula := hD' _ (hCp u hu v hv)
    let rr := shellPairInput p (shellEmbedLeft u+shellEmbedRight v)
    have hr₁ : rr.1=p.1 := by rw [show rr = _ from shellPairInput_embedding p u v]
    have hr₂ : rr.2.1=p.2.1 := by rw [show rr = _ from shellPairInput_embedding p u v]
    change D' (u,v)=rr.1*|rr.2.1*‖shellLocalDiff rr‖| * h (shellRescaledFrame rr) at hDformula
    rw [hDformula,hr₁,hr₂,abs_of_pos (mul_pos hb hdif)]
    calc
      _ ≤ (γ*l)*(p.1*p.2.1) := mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)
      _ ≤ (‖shellLocalDiff rr‖*h (shellRescaledFrame rr))*(p.1*p.2.1) :=
        mul_le_mul_of_nonneg_right (mul_le_mul hγ'' hh hl.le hdif.le) (by positivity)
      _ = _ := by ring
  have hx (u : E) (hu : u∈Bcell) : p.1 • (p.2.2.1+p.2.1 • u)∈ball (0:E) (9*(p.1/80)) := by
    have H := (hends _ (hKp u hu 0 (mem_closedBall_self hRloc))).1
    have H' := norm_smul_le (p.1) (shellCellFrame p (u,0)).2.1
    rw [show (shellCellFrame p (u,0)).2.1 = p.2.2.1+p.2.1 • u by unfold shellCellFrame; rw [shellPairInput_embedding]; rfl] at H H'
    rw [mem_ball,dist_zero_right]
    rw [Real.norm_eq_abs,abs_of_pos ha] at H'
    have Hn : ‖p.2.2.1+p.2.1 • u‖≤1/80 := by simpa [mem_closedBall,dist_zero_right] using H
    linarith [H'.trans (mul_le_mul_of_nonneg_left Hn ha.le)]
  have hy (v : E) (hv : v∈Bcell) : p.1 • (p.2.2.1+p.2.1 • (p.2.2.2+v))∈ball (0:E) (9*(p.1/80)) := by
    let u : E := 0
    have hu : u∈Bcell := mem_closedBall_self hRloc
    have H := (hends _ (hKp u hu v hv)).2
    have Hend := shellRescaledFrame_endpoint (shellPairInput p (shellEmbedLeft u+shellEmbedRight v)) (hsep u hu v hv)
    dsimp only at Hend
    rw [shellPairInput_embedding] at Hend
    have Hn : ‖p.2.2.1+p.2.1 • (p.2.2.2+v)‖≤1/80 := by
      simpa [shellCellFrame, shellPairInput_embedding,Hend,mem_closedBall,dist_zero_right] using H
    rw [mem_ball,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_pos ha]
    linarith [mul_le_mul_of_nonneg_left Hn ha.le]
  have hΦcont : ContinuousOn (Φ p.1) (O×ˢball (0:E) (9*(p.1/80))) := hΦraw.continuousOn.congr hΦeq
  have Hchart (i : Fin N) (θ : V) : gnomonicChart (e i) (T i) θ∈O :=
    hSphere _ (norm_gnomonicChart (e i) (T i) (Hframe i).1 (Hframe i).2 θ)
  have Hcont (i : Fin N) (x : E) (hx' : x∈ball (0:E) (9*(p.1/80))) :
      Continuous (fun θ => Φ p.1 (gnomonicChart (e i) (T i) θ,x)) := by
    apply continuous_iff_continuousOn_univ.mpr
    exact hΦcont.comp ((gnomonicChart_contDiff (e i) (T i)).continuous.prodMk continuous_const).continuousOn
      (fun θ _ => ⟨Hchart i θ,hx'⟩)
  have HHgeom := shellCell_intrinsic_geometry p ha hb D' Φraw Ψ eχ hi h e T Hframe Bcell Cparam O hSphere hCp hsep
    (fun i q hq hqχ => (Hcommon i q hq hqχ).2)
    (fun u hu v hv => hD' _ (hCp u hu v hv))
    (fun f hf hf₁ w hw => by rw [hf₁]; exact (Hraw f hf hf₁).2 w hw)
  have Hphase' (i : Fin N) (u : E) (hu : u∈Bcell) (v : E) (hv : v∈Bcell) (θ : V) :
      Φ p.1 (gnomonicChart (e i) (T i) θ,p.1 • (p.2.2.1+p.2.1 • (p.2.2.2+v))) -
      Φ p.1 (gnomonicChart (e i) (T i) θ,p.1 • (p.2.2.1+p.2.1 • u)) =
      ((shellCellFrame p (u,v)).1*(shellCellFrame p (u,v)).2.2.1)*zoomInversePhase Ψ (shellCellFrame p (u,v)) (gnomonicChart (e i) (T i) θ) := by
    rw [hΦeq ⟨Hchart i θ,hy v hv⟩,hΦeq ⟨Hchart i θ,hx u hu⟩]
    exact HHgeom.2 i u hu v hv θ
  have hPhase₁ (i : Fin N) (u : E) (hu : u∈Bcell) (r : ℝ) :
      Continuous (fun θ => shellCellPhase₁ p (Φ p.1) e T i ((r,θ),u)) := by
    have H := Hcont i _ (hx u hu)
    unfold shellCellPhase₁ realPhaseExp
    dsimp only
    exact (Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp (continuous_const.mul H)).mul continuous_const)).star
  have hPhase₂ (i : Fin N) (v : E) (hv : v∈Bcell) (r : ℝ) :
      Continuous (fun θ => shellCellPhase₂ p (Φ p.1) e T i ((r,θ),v)) := by
    have H := Hcont i _ (hy v hv)
    unfold shellCellPhase₂ realPhaseExp
    dsimp only
    exact (Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp (continuous_const.mul H)).mul continuous_const)).star
  have hrem := shellCell_inverse_remainder_from_partition (j:=j+1) p D' Ψ e T A S g w₀ Bcell measurableSet_closedBall
    Cparam hCp (fun q hq => (Hroot q hq).1) ha hb hsep Dist hdist
    hR hW hA₁ hA₂ hd₀ hd₁ hq hq₁ hratio hcontract a₁ a₂ hs₁ hs₂
    (by simpa [V] using hj₁) (by simpa [V] using hj₂) Cinv hCinv HB μ ν hμ hν
  obtain ⟨hcontract',hAmp,hbound,hgeom⟩ := hrem
  have HE := Henergy p D' (Φ p.1) Bcell
    (fun u hu v hv θ hθ => hJmem p hpTest θ hθ u hu v hv)
    HHgeom.1 (fun i u hu v hv θ _ _ => Hphase' i u hu v hv θ)
    hPhase₁ hPhase₂ a₁ a₂ ha₁ ha₂ hs₁ hs₂ μ ν measurableSet_closedBall hμ hν hΦm
    (mul_pos ha hb) hR hW hA₁ hA₂ hcontract' HS
    (fun x w hw k hk => hj₁ x w hw k (by omega)) (fun x w hw k hk => hj₂ x w hw k (by omega))
    Ψrad hΨrad hΨone Cangle hH w₀ hD'm Hwm
    hQ hq hqcontract (by simpa using hbudget) hAmp hCinv (by simpa [V] using hWpow) hd₀ hLoss hbound hgeom
  dsimp only at HE ⊢
  have hμ' : ∀ᵐ x ∂μ.prod ν, x.1∈Bcell := (Measure.ae_prod_iff_ae_ae (measurableSet_closedBall.preimage measurable_fst)).mpr
    (hμ.mono (fun _ h => Eventually.of_forall (fun _ => h)))
  have hν' : ∀ᵐ x ∂μ.prod ν, x.2∈Bcell := (Measure.ae_prod_iff_ae_ae (measurableSet_closedBall.preimage measurable_snd)).mpr
    (Eventually.of_forall (fun _ => hν))
  have heqTarget : ∀ r, shellPhysicalTargetAggregate μ ν (fun x => Dist (shellCellFrame p x)) (fun x => a₁ (x.1,w₀ (shellCellFrame p x))*star (a₂ (x.2,w₀ (shellCellFrame p x)))) n (p.1*p.2.1)⁻¹ r =
      shellPhysicalTargetAggregate μ ν D' (fun x => a₁ (x.1,w₀ (shellCellFrame p x))*star (a₂ (x.2,w₀ (shellCellFrame p x)))) n (p.1*p.2.1)⁻¹ r := by
    intro r
    unfold shellPhysicalTargetAggregate
    apply integral_congr_ae
    filter_upwards [hμ',hν'] with x hx₁ hx₂
    rw [hdist x.1 hx₁ x.2 hx₂]
  change ENNReal.ofReal (((p.1*p.2.1)⁻¹)⁻¹)*(∫⁻ r in Icc (R/2) (2*R), ‖shellPhysicalTargetAggregate μ ν (fun x => Dist (shellCellFrame p x)) (fun x => a₁ (x.1,w₀ (shellCellFrame p x))*star (a₂ (x.2,w₀ (shellCellFrame p x)))) n (p.1*p.2.1)⁻¹ r‖ₑ^2) ≤ _
  have ht : (∫⁻ r in Icc (R/2) (2*R), ‖shellPhysicalTargetAggregate μ ν (fun x => Dist (shellCellFrame p x)) (fun x => a₁ (x.1,w₀ (shellCellFrame p x))*star (a₂ (x.2,w₀ (shellCellFrame p x)))) n (p.1*p.2.1)⁻¹ r‖ₑ^2) =
      ∫⁻ r in Icc (R/2) (2*R), ‖shellPhysicalTargetAggregate μ ν D' (fun x => a₁ (x.1,w₀ (shellCellFrame p x))*star (a₂ (x.2,w₀ (shellCellFrame p x)))) n (p.1*p.2.1)⁻¹ r‖ₑ^2 := by
    apply lintegral_congr
    intro r
    rw [heqTarget r]
  rw [ht]
  simpa only [V, finrank_euclideanSpace_fin] using HE
end
end Falconer
