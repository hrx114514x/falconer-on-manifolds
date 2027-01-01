import Falconer.ActualAffineNamedOuterPhaseFamilyRoot
import Falconer.ActualLiteralPositivePhysicalTest
import Falconer.ActualNamedAHighRuleNonempty
import Falconer.ActualLiteralSharedMetricComparison
import Falconer.ActualLiteralFarAffineFamily
import Falconer.ActualLiteralSamePhaseRootStationary
import Falconer.ActualLiteralFarNormalizedBall
import Falconer.ActualLiteralPhysicalPtest
import Falconer.ActualLiteralOuterClassGeometryPacketExistsVarying
import Falconer.ActualZoomGivenRootLipschitz

open Set Metric MeasureTheory ChartedSpace
open scoped ContDiff InnerProductSpace ENNReal BigOperators Manifold
namespace Falconer
noncomputable section
open Classical
set_option maxHeartbeats 3000000
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [FiniteDimensional ℝ E] [HasContDiffBump E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E]
  [HasContDiffBump (FixedFrameMorseParameter E)]
  [MeasurableSpace (ShellPairSpace E)] [BorelSpace (ShellPairSpace E)]
  [IsFiniteMeasure ((volume : Measure E).toSphere)]

/-- Fixed physical phase and direction determine the later genuine
varying-level original class geometry, including both bad fibre
families, for any actual prepared separated pair. -/
def ActualLiteralFixedOuterGeometryRule (Ψ:ℝ×(E×E)→ℝ) (e:ℝ) (Φ:E×E→ℝ)
    (c:ℝ) (hc:0 < c) (w:E×E→DirectionSphere E) : Prop :=
  ∀ {d:ℕ} (b:OrthonormalBasis (Fin d) ℝ E) (o:E) (C:FrostmanCube d)
    (Bfull Rball:ℝ) (hRball:2 ≤ Rball) (hBfull:0 ≤ Bfull) (hBfullR:Bfull ≤ Rball*C.side)
    (hBfullLow:Real.sqrt d*C.side ≤ Bfull)
    (hrootZ:suffixPhysicalCube b o C⊆closedBall (0:E) (e/80))
    (σ₀ err:ℝ) (hσ₀:0 < σ₀) (herr:0 ≤ err)
    (Jseq:ℕ→ℝ) (Cj:ℝ) (pj:ℕ) (hCj:0 ≤ Cj)
    (hJseq:∀ N,0 < Jseq N) (hJbound:∀ N,Jseq N ≤ Cj*((N:ℝ)+1)^pj)
    (hErrσ:err ≤ σ₀) (loss:ℕ) (hLoss:250*d+6 ≤ loss),
    ∀ (hd:0 < d) (μ ν:Measure E) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμroot:μ (suffixPhysicalCube b o C)=1) (hνroot:ν (suffixPhysicalCube b o C)=1)
    (s lam κ β:ℝ) (hs:(d:ℝ)/2 < s) (herrp:0 < err) (hlam:0 < lam) (hlam1:lam ≤ 1)
    (hlamσ:lam ≤ σ₀) (hκ:0 < κ) (hβ:0 < β) (hsmall:β+(err+lam+κ) < (s-(d:ℝ)/2)/4)
    (hμ:FrostmanBound μ s) (hν:FrostmanBound ν s)
    (q:ℕ→ℕ) (σ:ℕ→ℝ) (ΓN Gs:ℕ→Set (E×E))
    (K:ℝ≥0∞) (hK:K < ⊤) (rateg:ℝ) (hrateg:0 < rateg) (Nprep:ℕ)
    (hσ:∀ N ≥ Nprep,σ₀ ≤ σ N) (hq:∀ N ≥ Nprep,0 < q N)
    (hG:∀ N ≥ Nprep,MeasurableSet (Gs N))
    (hcap:∀ N ≥ Nprep,radialCapEstimate
      (radialOriginalPinTest μ ν (fun x y=>(w (x,y):E)) (fun y x=>(w (x,y):E))) (Gs N) ((d:ℝ)/2) (σ N) N)
    (hgeom:∀ N ≥ Nprep,(μ.prod ν) (ΓN N\Gs N) ≤ K*ENNReal.ofReal (((2:ℝ)^N)^(-rateg))),
    ∃ P : ActualLiteralOuterGeometryPacketVarying b o C μ ν Ψ e Φ Bfull s err lam κ β c Jseq hc q σ ΓN Gs w,
      P.loss=loss ∧ Nprep ≤ P.N₀

/-- Everything in this packet is chosen before the pair of original
laws, their half-open cube, or any dyadic depth. The actual A, B,
far and test fields all refer to the identical normalized Ψ and
Borel physical phase Φ e, root w₀, and original Borel distance. -/
structure ActualLiteralFixedAffineAnalytic (n j JB Jfar:ℕ) [Fact (Module.finrank ℝ E=n+2)]
    (D:E×E→ℝ) (U:Set E) where
  metricRadius : ℝ
  m : ℝ
  M : ℝ
  metricRadius_pos : 0 < metricRadius
  m_pos : 0  <  m
  M_pos : 0  <  M
  c : ℝ
  c_eq : c=min (1/16) (m/8)
  c_pos : 0 < c
  c_half : c ≤ 1/2
  c_metric : 4*c ≤  m
  sep : ℝ
  sep_eq : sep=c/(2*M)
  sep_pos : 0 < sep
  dmin : ℝ
  dmin_eq : dmin=m*sep
  dmin_pos : 0 < dmin
  dmax : ℝ
  dmax_eq : dmax=3*M
  dmax_pos : 0 < dmax
  Rloc : ℝ
  Rloc_eq : Rloc=sep/8
  Rloc_pos : 0 < Rloc
  γ : ℝ
  γ_eq : γ=sep/2
  γ_pos : 0 < γ
  separation_margin : 2*Rloc+γ ≤ sep
  Bmax : ℝ
  Bmax_eq : Bmax=max sep (dmax/m)
  Bmax_pos : 0 < Bmax
  e : ℝ
  e_pos : 0 < e
  e_one : e ≤ 1
  e_metric : e/80 ≤  metricRadius
  root_U : closedBall (0:E) metricRadius⊆U
  metric : ∀ x∈closedBall (0:E) metricRadius,∀ y∈closedBall (0:E) metricRadius,
    m*dist x y ≤ D (x,y) ∧ D (x,y) ≤ M*dist x y
  diag : ∀ x∈closedBall (0:E) metricRadius,D (x,x)=0
  symmetry : ∀ x∈closedBall (0:E) metricRadius,∀ y∈closedBall (0:E) metricRadius,D (x,y)=D (y,x)
  D_meas : Measurable D
  ε : ℝ
  ε_pos : 0 < ε
  e_phase : e ≤ ε/2
  O : Set E
  O_open : IsOpen O
  sphere_O : ∀ w:E,‖w‖=1→w∈O
  Ψ : ℝ×(E×E)→ℝ
  Φ : ℝ→E×E→ℝ
  Φraw : E×E→ℝ
  phase_eq_raw : EqOn (Φ e) Φraw (O×ˢball (0:E) (9*(e/80)))
  phase_meas : Measurable (Φ e)
  phase_smooth : ContDiffOn ℝ ∞ (Φ e) (O×ˢball (0:E) (9*(e/80)))
  phase_norm : ∀ w x,w∈O→x∈ball (0:E) (9*(e/80))→Φ e (w,x)=e*Ψ (e,(w,e⁻¹ • x))
  phase_odd : ∀ w:E,‖w‖=1→∀ x∈ball (0:E) (9*(e/80)),Φ e (-w,x)= -Φ e (w,x)
  Ψ_smooth : ContDiffOn ℝ ∞ Ψ (Ioo (-ε) ε×ˢ(O×ˢball (0:E) (1/4)))
  Ψ_flat : ∀ w∈O,∀ x∈ball (0:E) (1/4),Ψ (0,(w,x))=⟪x,radialNormalize w⟫_ℝ
  Ψ_radial : ∀ a∈Ioo (-ε) ε,∀ w₁∈O,∀ w₂∈O,∀ x∈ball (0:E) (1/4),
    radialNormalize w₁=radialNormalize w₂→Ψ (a,(w₁,x))=Ψ (a,(w₂,x))
  Ψ_odd : ∀ a∈Ioo (-ε) ε,∀ w∈O,-w∈O→∀ x∈ball (0:E) (1/4),Ψ (a,(-w,x))= -Ψ (a,(w,x))
  w₀ : FixedFrameMorseParameter E→E
  pole : DirectionSphere E
  w₀_meas : Measurable w₀
  dir_meas : Measurable (actualLiteralBorelRoot e w₀ pole)
  frame_meas : Measurable (actualLiteralBorelFrameDistance D)
  root_positive : ∀ p∈Icc (-(ε/2)) (ε/2)×ˢretainedCompactSegments (closedBall (0:E) (1/80)) (2*(1/80:ℝ)),
    ‖w₀ p‖=1 ∧ zoomAngularGradient Ψ p.1 ((w₀ p,p.2.1),p.2.2)=0 ∧ 0 < zoomInversePhase Ψ p (w₀ p)
  root_classification : ∀ p∈Icc (-(ε/2)) (ε/2)×ˢretainedCompactSegments (closedBall (0:E) (1/80)) (2*(1/80:ℝ)),
    ∀ w:E,‖w‖=1→(zoomAngularGradient Ψ p.1 ((w,p.2.1),p.2.2)=0 ↔ w=w₀ p∨w= -w₀ p)
  rootLip : ℝ
  rootLip_pos : 0 < rootLip
  root_lipschitz : ∀ p∈({e}×ˢretainedCompactSegments (closedBall (0:E) (1/80)) (2*(1/80:ℝ))),
    ∀ p'∈({e}×ˢretainedCompactSegments (closedBall (0:E) (1/80)) (2*(1/80:ℝ))),dist (w₀ p) (w₀ p') ≤ rootLip*dist p p'
  root_touch : ∀ x∈closedBall (0:E) (e/80),∀ y∈closedBall (0:E) (e/80),x≠y→
    let p := smoothPatchPhysicalMorseParameter e (x,y)
    p∈({e}×ˢretainedCompactSegments (closedBall (0:E) (1/80)) (2*(1/80:ℝ))) ∧
    (actualLiteralBorelRoot e w₀ pole (x,y):E)=w₀ p ∧ ‖w₀ p‖=1 ∧ Φ e (w₀ p,y)-Φ e (w₀ p,x)=D (x,y)
  phase_gap : ∀ x∈closedBall (0:E) (e/80),∀ y∈closedBall (0:E) (e/80),∀ w:DirectionSphere E,|Φ e (w,x)-Φ e (w,y)| ≤ D (x,y)
  reversed_frame : ∀ x∈closedBall (0:E) (e/80),∀ y∈closedBall (0:E) (e/80),x≠y→
    D (x,y)=actualLiteralBorelFrameDistance D (smoothPatchPhysicalMorseParameter e (y,x))
  reversed_critical : ∀ x∈closedBall (0:E) (e/80),∀ y∈closedBall (0:E) (e/80),x≠y→∀ w:E,‖w‖=1→
    let p := smoothPatchPhysicalMorseParameter e (y,x)
    zoomAngularGradient Ψ p.1 ((w,p.2.1),p.2.2)=0→w=(actualLiteralBorelRoot e w₀ pole (x,y):E)∨w= -(actualLiteralBorelRoot e w₀ pole (x,y):E)
  d₀ : ℝ
  d₀_pos : 0 < d₀
  d₀_one : d₀ ≤ 1
  Cinv : ℝ
  Cinv_nonneg : 0 ≤ Cinv
  Cgeom : ℝ
  Cgeom_nonneg : 0 ≤ Cgeom
  Ncap : ℕ
  capPole : Fin Ncap→E
  tangent : Fin Ncap→EuclideanSpace ℝ (Fin (n+1))→ₗᵢ[ℝ] E
  words : Fin Ncap→ℕ→Finset (ZoomInverseWord (EuclideanSpace ℝ (Fin (n+1))))
  cap : Fin Ncap→E→ℝ
  Lchart : Fin Ncap→(ℝ×EuclideanSpace ℝ (Fin (n+1)))≃L[ℝ] E
  Md : ℝ
  Md_pos : 0  <  Md
  tags_nonempty : Nonempty (ShellWordTag words (j+1))
  cap_unit : ∀ i,‖capPole i‖=1∧∀ z,⟪capPole i,tangent i z⟫_ℝ=0
  cap_smooth : ∀ i,ContDiff ℝ ∞ (cap i)∧HasCompactSupport (cap i)
  Lchart_eq : ∀ i t z,Lchart i (t,z)=t • capPole i+tangent i z
  cap_support : ∀ i,tsupport (cap i)⊆{w | 0 < ((Lchart i).symm w).1}
  cap_one : ∀ i θ,θ∈closedBall (0:EuclideanSpace ℝ (Fin (n+1))) Md→cap i (gnomonicChart (capPole i) (tangent i) θ)=1
  A : ActualNamedAHighRule (n+1) j ε d₀ Cinv Cgeom Ncap capPole tangent words cap Lchart Md w₀ Φ
    (actualLiteralBorelFrameDistance D) (actualLiteralPhysicalPtest (actualLiteralHighPtest (E:=E) Rloc γ Bmax) e Rloc (closedBall (0:E) (e/80)))
    (retainedCompactSegments (closedBall (0:E) (1/80)) (2*(1/80:ℝ))) Rloc
  MB : ℝ
  MB_nonneg : 0 ≤ MB
  εB : ℝ
  εB_pos : 0 < εB
  e_B : e < εB
  CB : ℝ
  CB_nonneg : 0 ≤ CB
  Ccap : ℝ
  Ccap_one : 1 ≤ Ccap
  B : ActualBRuleOnACollar n JB Ψ ε MB εB CB Ccap
  Kstat : ℕ
  cpos : Fin Kstat→FixedFrameMorseParameter E→(E→ℂ)→ℕ→ℂ
  cneg : Fin Kstat→FixedFrameMorseParameter E→(E→ℂ)→ℕ→ℂ
  Bc : ℝ
  Bc_nonneg : 0 ≤ Bc
  Ustat : ℝ
  Ustat_pos : 0 < Ustat
  Tstat : ℝ
  Tstat_nonneg : 0 ≤ Tstat
  far : ActualLiteralFarStationaryFamily Ψ (n+1) Jfar Kstat
    ({e}×ˢretainedCompactSegments (closedBall (0:E) (1/80)) (2*(1/80:ℝ)))
    (actualLiteralBorelFrameDistance D) cpos cneg Bc Ustat Tstat
  outer : ActualLiteralFixedOuterGeometryRule Ψ e (Φ e) c c_pos (actualLiteralBorelRoot e w₀ pole)

/-- Choose the actual fixed local analytic package before any
Frostman law or dyadic class. The metric collar comes from the same
shared actual spray, and the single normalized affine phase supplies
all later A/B/far tests and the physical Borel direction. -/
theorem exists_actualLiteral_fixed_affine_analytic
    (n j JB Jfar:ℕ) (hj : 1 ≤ j) [Fact (Module.finrank ℝ E=n+2)]
    [HasContDiffBump (FixedFrameMorseParameter E × EuclideanSpace ℝ (Fin (n+1)))]
    [HasContDiffBump (ShellAngularParameter E (EuclideanSpace ℝ (Fin (n+1))) × ShellPairSpace E)]
    {Mfd : Type} [TopologicalSpace Mfd] [T2Space Mfd] [ChartedSpace E Mfd] [IsManifold 𝓘(ℝ,E) 1 Mfd]
    {Gorig : E→E→L[ℝ] E} {U : Set E} {z : Mfd} {Q : Mfd→E→ℝ} {scale : ℝ}
    (o:E) (Lnorm:E≃L[ℝ] E) (hs : 0 < scale) (hUchart : (fun u:E=>o+Lnorm u) '' U⊆(chartAt E z).target)
    (hGorig : ContinuousOn Gorig ((fun u:E=>o+Lnorm u) '' U))
    (hpull : ∀ u∈(fun u:E=>o+Lnorm u) '' U, ∀ v:E, ⟪Gorig u v,v⟫_ℝ=scale^2*Q ((chartAt E z).symm u)
      (mfderivWithin 𝓘(ℝ,E) 𝓘(ℝ,E) (extChartAt 𝓘(ℝ,E) z).symm (range (𝓘(ℝ,E))) u v))
    (hU : IsOpen U) (hG : ContDiffOn ℝ ∞ (actualMetricAffinePullback Gorig o Lnorm) U)
    (hp : ∀ x∈U, ∀ v≠0, 0 < ⟪actualMetricAffinePullback Gorig o Lnorm x v,v⟫_ℝ)
    (hsym : ∀ x∈U, ∀ v w, ⟪actualMetricAffinePullback Gorig o Lnorm x v,w⟫_ℝ=⟪actualMetricAffinePullback Gorig o Lnorm x w,v⟫_ℝ)
    (h0 : (0:E)∈U) (hG0 : actualMetricAffinePullback Gorig o Lnorm 0=ContinuousLinearMap.id ℝ E)
    (hnz : ∃ x:E,‖x‖≠0)
    (D:E×E→ℝ) (hD:Measurable D)
    (hIntrinsic : ∀ p:E×E,p.1∈U→p.2∈U→
      D p=sInf ((fun P : IntrinsicPiecewisePath Q ((chartAt E z).symm (o+Lnorm p.2))
        ((chartAt E z).symm (o+Lnorm p.1))=>scale*P.length) '' univ))
    {Exp Log:E×E→E} {S T:Set (E×E)} {Ray:ℝ×(E×E)→E×E} {δ:ℝ}
    (hδ:0 < δ) (hCert:ActualSharedSprayCertificate (actualMetricAffinePullback Gorig o Lnorm) U Exp Log S T Ray δ D)
    (hS:IsOpen S) (hT:IsOpen T) (hExp:ContDiffOn ℝ ∞ Exp S) (hLog:ContDiffOn ℝ ∞ Log T)
    (hRight:∀ p∈T,(p.1,Log p)∈S∧Exp (p.1,Log p)=p.2)
    (hLeft:∀ p∈S,(p.1,Exp p)∈T∧Log (p.1,Exp p)=p.2) :
    ∃ P : ActualLiteralFixedAffineAnalytic n j JB Jfar D U, ActualAffineOuterPhaseFamily Q scale z o Lnorm P.ε P.O P.Ψ P.w₀ P.Φ := by
  obtain ⟨metricRadius,hMetricRadius,m,hm,M,hM,hRootU,hMetric,hDiag,hSym⟩ :=
    actualLiteral_shared_metric_comparison hδ hCert hS hT hExp hLog hRight hLeft hG.continuousOn hp
  let c := min (1/16:ℝ) (m/8)
  have hc : 0 < c := lt_min (by norm_num) (div_pos hm (by norm_num))
  have hcHalf : c ≤ 1/2 := (min_le_left _ _).trans (by norm_num)
  have hcMetric : 4*c ≤  m := by
    have H : c ≤  m/8 := min_le_right _ _
    linarith
  let sep := c/(2*M)
  have hsep : 0 < sep := by dsimp [sep]; positivity
  let dmin := m*sep
  have hdmin : 0 < dmin := mul_pos hm hsep
  let dmax := 3*M
  have hdmax : 0 < dmax := by dsimp [dmax]; positivity
  let Rloc := sep/8
  have hRloc : 0 < Rloc := by dsimp [Rloc]; positivity
  let γ := sep/2
  have hγ : 0 < γ := by dsimp [γ]; positivity
  have hmargin : 2*Rloc+γ ≤ sep := by dsimp [Rloc,γ]; linarith
  let Bmax := max sep (dmax/m)
  have hBmax : 0 < Bmax := hsep.trans_le (le_max_left _ _)
  let Ptest := actualLiteralHighPtest (E:=E) Rloc γ Bmax
  have hPtest := actualLiteralHighPtest_compact (E:=E) Rloc γ Bmax
  have hSep : ∀ p∈Ptest,2*Rloc+γ ≤ ‖p.2.2.2‖ := fun p hp=>hp.2.2.2.2
  let K := retainedCompactSegments (closedBall (0:E) (1/80)) (2*(1/80:ℝ))
  obtain ⟨ε,hε,d₀,hd₀,hd₀₁,Cinv,hCinv,Cgeom,hCgeom,Ncap,capPole,Tc,words,cap,Lchart,Md,w₀,Φ,Ψ,O,
    hMd,hUnit,hCap,hLchart,hSupport,hCapOne,hPhase,hRoot,hClass,HA,MB,hMB,εB,hεB,CB,hCB,Ccap,hCcap,HB⟩ :=
    exists_actual_affine_named_outer_phase_family_root n j JB o Lnorm hs hUchart hGorig hpull hU hG hp hsym h0 hG0 hnz hPtest hRloc.le hγ hSep
  have hHalf : Ioo (-(ε/2)) (ε/2)⊆Ioo (-ε) ε :=
    Ioo_subset_Ioo (by linarith) (by linarith)
  have hΨHalf : ContDiffOn ℝ ∞ Ψ (Ioo (-(ε/2)) (ε/2)×ˢ(O×ˢball (0:E) (1/4))) :=
    hPhase.smooth_normalized.mono (Set.prod_mono hHalf Subset.rfl)
  have HΦ : ∀ a∈Ioo 0 (ε/2),∃ r > (0:ℝ),r=a/80∧
      ∃ Φraw : E×E→ℝ,ContDiffOn ℝ ∞ Φraw (O×ˢball (0:E) (9*r)) ∧
      (∀ q x,q∈O→x∈ball (0:E) (9*r)→Φraw (q,x)=a*Ψ (a,(q,a⁻¹ • x))) ∧
      (∀ q q' x,q∈O→q'∈O→x∈ball (0:E) (9*r)→ radialNormalize q'=radialNormalize q→Φraw (q',x)=Φraw (q,x)) ∧
      (∀ q x,q∈O→-q∈O→x∈ball (0:E) (9*r)→Φraw (-q,x)= -Φraw (q,x)) ∧
      ∀ q∈O,‖q‖=1→∀ x∈closedBall (0:E) r,∀ y∈closedBall (0:E) r,
        fderiv ℝ (fun u=>Φraw (u,y)-Φraw (u,x)) q=0→
        sInf ((fun p:IntrinsicPiecewisePath Q ((chartAt E z).symm (o+Lnorm x))
          ((chartAt E z).symm (o+Lnorm y))=>scale*p.length) '' univ)=|Φraw (q,y)-Φraw (q,x)| := by
    intro a ha
    obtain ⟨Φraw,hWitness,_,_,hEq,hInv,hOdd⟩ := hPhase.actual_at_scale a ha.1 ha.2.le
    exact ⟨a/80,div_pos ha.1 (by norm_num),rfl,Φraw,hWitness.smooth_phase,hEq,hInv,hOdd,hWitness.critical_path⟩
  obtain ⟨εfar,hεfar,hεfarδ,Kstat,cpos,cneg,Bc,hBc,Ustat,hUstat,Tstat,hTstat,HF⟩ :=
    actualLiteralFar_affine_stationary_family n Jfar z Q scale o Lnorm Ψ (half_pos hε)
      hPhase.open_angle hPhase.sphere_angle hΨHalf hPhase.flat_normalized
      (fun a ha q q' x hq hq' hx h=>hPhase.radial_normalized a (hHalf ha) q' hq' q hq x hx h)
      (fun a ha q x hq hneg hx=>hPhase.odd_normalized a (hHalf ha) q hq hneg x hx) HΦ
  have hK := retainedCompactSegments_compact (isCompact_closedBall (0:E) (1/80)) (2*(1/80:ℝ))
  have hBall : closedBall (0:E) (1/80)⊆ball (0:E) (1/4) := closedBall_subset_ball (by norm_num)
  have hends : ∀ p∈K,p.1∈ball (0:E) (1/4) ∧ p.1+p.2.1 • p.2.2∈ball (0:E) (1/4) :=
    fun p hp=>⟨hBall hp.1.1,hBall hp.2⟩
  have hunit : ∀ p∈K,‖p.2.2‖=1 := fun p hp=>by simpa [mem_sphere,dist_zero_right] using hp.1.2.2
  obtain ⟨εLip,hεLip,hεLipδ,Lip,hLip,HLip⟩ := actualZoom_given_positiveRoot_lipschitz (n+1)
    hε hPhase.open_angle isOpen_ball (convex_ball _ _) hPhase.smooth_normalized hPhase.flat_normalized hPhase.sphere_angle
    hPhase.radial_normalized hPhase.odd_normalized hK hends hunit w₀ hRoot
  obtain ⟨εouter,hεouter,hεouterδ,Houter⟩ := exists_actualLiteral_outer_geometry_packet_varying (n+1)
    hε hPhase.open_angle isOpen_ball (convex_ball _ _) hPhase.smooth_normalized hPhase.flat_normalized hPhase.sphere_angle
    hPhase.radial_normalized hPhase.odd_normalized (1/80) hBall
  let e := min 1 (min (ε/4) (min (εB/2) (min (εfar/4) (min (εLip/4) (min (εouter/2) metricRadius)))))
  have he : 0 < e := lt_min zero_lt_one (lt_min (by positivity) (lt_min (by positivity) (lt_min (by positivity)
    (lt_min (by positivity) (lt_min (by positivity) hMetricRadius)))))
  have he1 : e ≤ 1 := min_le_left _ _
  have heε₄ : e ≤ ε/4 := (min_le_right _ _).trans (min_le_left _ _)
  have heB₂ : e ≤ εB/2 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have heFar₄ : e ≤ εfar/4 := (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have heLip₄ : e ≤ εLip/4 := (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
  have heOuter₂ : e ≤ εouter/2 := (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))))
  have heMetric : e ≤  metricRadius := (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))))
  have heε : e ≤ ε/2 := by linarith
  have heB : e < εB := by linarith
  have heFar : e ≤ εfar/2 := by linarith
  have heLip : e ≤ εLip/2 := by linarith
  have heOuter : e < εouter := by linarith
  let Z := closedBall (0:E) (e/80)
  let V := ball (0:E) (9*(e/80))
  have heMetric' : e/80 ≤  metricRadius := by linarith
  have hZmetric : Z⊆closedBall (0:E) metricRadius := closedBall_subset_closedBall heMetric'
  have hZU : Z⊆U := hZmetric.trans hRootU
  have hZV : Z⊆V := closedBall_subset_ball (by linarith)
  obtain ⟨Φraw,hWitness,hΦm,hEq,hNorm,hInv,hOdd⟩ := hPhase.actual_at_scale e he heε
  have hΦsmooth := hWitness.smooth_phase.congr hEq
  have hΦnorm : ∀ w x,w∈O→x∈V→Φ e (w,x)=e*Ψ (e,(w,e⁻¹ • x)) := by
    intro w x hw hx
    rw [hEq ⟨hw,hx⟩,hNorm _ _ hw hx]
  have hΦodd : ∀ w:E,‖w‖=1→∀ x∈V,Φ e (-w,x)= -Φ e (w,x) := by
    intro w hw x hx
    have hwO := hPhase.sphere_angle w hw
    have hnO := hPhase.sphere_angle (-w) (by simpa using hw)
    rw [hEq ⟨hnO,hx⟩,hEq ⟨hwO,hx⟩,hOdd w x hwO hnO hx]
  have hDforward : ∀ x∈Z,∀ y∈Z,D (x,y)=sInf ((fun path:IntrinsicPiecewisePath Q
      ((chartAt E z).symm (o+Lnorm x)) ((chartAt E z).symm (o+Lnorm y))=>scale*path.length) '' univ) := by
    intro x hx y hy
    rw [hSym x (hZmetric hx) y (hZmetric hy)]
    exact hIntrinsic (y,x) (hZU hy) (hZU hx)
  have hFstat := HF e (1/80) he heFar (by norm_num) le_rfl D Z
    (by dsimp [Z]; rw [show e*(1/80:ℝ)=e/80 by ring]) hDforward
  have hA' := ActualNamedAHighRule.affine_borel (n+1) j ε d₀ Cinv Cgeom Ncap capPole Tc words cap Lchart Md w₀ Φ Ptest K Rloc
    Q scale z o Lnorm D Z e HA hDforward
  obtain ⟨u,hu⟩ := hnz
  let pole : DirectionSphere E := ⟨radialNormalize u,by
    rw [mem_sphere,dist_zero_right]
    exact norm_radialNormalize_of_ne_zero _ (norm_ne_zero_iff.mp hu)⟩
  obtain ⟨pTest,hpTest,hpTestE,hpTestPos,hpTestGeom,hpTestD⟩ :=
    actualLiteral_positive_physical_test e sep Rloc γ Bmax m he he1 hsep hRloc hγ hmargin
      (le_max_left _ _) hm pole D (fun x hx y hy=>(hMetric x (hZmetric hx) y (hZmetric hy)).1)
  have hTag := actualNamedAHighRule_nonempty (n+1) j hj ε d₀ Cinv Cgeom hd₀ Ncap capPole Tc words cap Lchart Md w₀ Φ
    (actualLiteralBorelFrameDistance D) (actualLiteralPhysicalPtest Ptest e Rloc Z) K Rloc hRloc.le hA'
    pTest hpTest (hpTestE.symm ▸ he) (hpTestE.symm ▸ heε) hpTestPos hpTestGeom hpTestD
  have hDirM := actualLiteralBorelRoot_measurable e w₀ hPhase.measurable_angle pole
  have hFrameM := actualLiteralBorelFrameDistance_measurable D hD
  have hPhysicalPoint (x:E) (hx:x∈closedBall (0:E) (1/80)) : e • x∈Z := by
    rw [mem_closedBall,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_pos he]
    have H : ‖x‖ ≤ 1/80 := by simpa [mem_closedBall,dist_zero_right] using hx
    exact (mul_le_mul_of_nonneg_left H he.le).trans_eq (by ring)
  have hTouch : ∀ p∈Icc (-(ε/2)) (ε/2)×ˢK,p.1=e→0 < p.2.2.1→
      Φ e (w₀ p,e • (p.2.1+p.2.2.1 • p.2.2.2))-Φ e (w₀ p,e • p.2.1)=actualLiteralBorelFrameDistance D p := by
    intro p hp heq hp'
    have hy := hPhysicalPoint _ hp.2.1.1
    have hx := hPhysicalPoint _ hp.2.2
    have hw := hPhase.sphere_angle _ (hRoot p hp).1
    have hTouchRaw := (hWitness.touch p hp heq hp').2
    have hDframe : actualLiteralBorelFrameDistance D p=actualAffineIntrinsicZoomDistance Q scale z o Lnorm p := by
      unfold actualLiteralBorelFrameDistance actualAffineIntrinsicZoomDistance
      rw [heq]
      exact hDforward _ hy _ hx
    rw [hEq ⟨hw,hZV hx⟩,hEq ⟨hw,hZV hy⟩,hDframe]
    exact hTouchRaw
  have hDcanon : ∀ x∈Z,∀ y∈Z,x≠y→D (x,y)=actualLiteralBorelFrameDistance D (smoothPatchPhysicalMorseParameter e (x,y)) := by
    intro x hx y hy hne
    exact (actualLiteralBorelFrameDistance_canonical D e he x y hne).symm
  have hMax : ∀ x∈Z,∀ y∈Z,∀ w:E,‖w‖=1→-D (x,y) ≤ Φ e (w,y)-Φ e (w,x)∧Φ e (w,y)-Φ e (w,x) ≤ D (x,y) := by
    intro x hx y hy w hw
    obtain ⟨q,hq,_,_,hExt⟩ := hWitness.extrema x hx y hy
    have H := hExt w hw
    dsimp only at H
    rw [←hDforward x hx y hy] at H
    rw [hEq ⟨hPhase.sphere_angle _ hw,hZV hy⟩,hEq ⟨hPhase.sphere_angle _ hw,hZV hx⟩]
    exact H
  obtain ⟨hRootTouch,hGap,hReverse⟩ := actualLiteral_same_phase_stationary_root hε he heε hPhase.open_angle isOpen_ball (convex_ball _ _)
    hPhase.smooth_normalized hPhase.flat_normalized hPhase.sphere_angle hBall w₀ pole (Φ e) D (actualLiteralBorelFrameDistance D)
    Z Subset.rfl (fun p hp=>(hRoot p hp).1) hClass hTouch hDcanon hMax
  have hLip' : ∀ p∈({e}×ˢK),∀ p'∈({e}×ˢK),dist (w₀ p) (w₀ p') ≤ Lip*dist p p' := by
    have hsub : ({e}×ˢK)⊆Icc (-(εLip/2)) (εLip/2)×ˢK := by
      apply Set.prod_mono _ Subset.rfl
      intro t ht
      have ht' : t=e := ht
      subst t
      exact ⟨by linarith,heLip⟩
    exact fun p hp p' hp'=>HLip p (hsub hp) p' (hsub hp')
  have hRootTouch' : ∀ x∈Z,∀ y∈Z,x≠y→
      let p := smoothPatchPhysicalMorseParameter e (x,y)
      p∈({e}×ˢK)∧(actualLiteralBorelRoot e w₀ pole (x,y):E)=w₀ p∧‖w₀ p‖=1∧Φ e (w₀ p,y)-Φ e (w₀ p,x)=D (x,y) := by
    intro x hx y hy hne
    obtain ⟨hp,hdir,hu,ht⟩ := hRootTouch x hx y hy hne
    exact ⟨⟨rfl,hp.2⟩,hdir,hu,ht⟩
  have hReverseD : ∀ x∈Z,∀ y∈Z,x≠y→D (x,y)=actualLiteralBorelFrameDistance D (smoothPatchPhysicalMorseParameter e (y,x)) := by
    intro x hx y hy hne
    rw [actualLiteralBorelFrameDistance_canonical D e he y x hne.symm]
    exact hSym x (hZmetric hx) y (hZmetric hy)
  have hOuter' : ActualLiteralFixedOuterGeometryRule Ψ e (Φ e) c hc (actualLiteralBorelRoot e w₀ pole) := by
    intro d b o' C Bfull Rball hRball hBfull hBfullR hBfullLow hrootZ σ₀ err hσ₀ herr Jseq Cj pj hCj hJseq hJbound hErrσ loss hLoss
    have hscaled : ∀ x∈suffixPhysicalCube b o' C,e⁻¹ • x∈closedBall (0:E) (1/80) := by
      intro x hx
      have H := (actualLiteralFar_normalized_ball_iff e (1/80) he x).2 (by
        rw [show e*(1/80:ℝ)=e/80 by ring]; exact hrootZ hx)
      change (0:E)+e⁻¹ • x∈closedBall (0:E) (1/80) at H
      simpa only [zero_add] using H
    intro hd μ ν _ _ hμroot hνroot s lam κ β hs' herrp hlam hlam1 hlamσ hκ hβ hsmall hμ hν q σ ΓN Gs Kbad hKbad rateg hrateg Nprep hσ hq hG hcap hgeom
    exact Houter e he heOuter b o' C Bfull Rball hRball hBfull hBfullR hBfullLow (Φ e) V Z isOpen_ball
      (isCompact_closedBall _ _) hZV hrootZ (fun w hw x hx=>hΦnorm w x hw hx) hΦsmooth hΦodd hscaled σ₀ err c hσ₀ herr hc Jseq Cj pj hCj hJseq hJbound hErrσ loss hLoss
      hd μ ν hμroot hνroot s lam κ β hs' herrp hlam hlam1 hlamσ hκ hβ hsmall hμ hν q σ ΓN Gs _ hDirM Kbad hKbad rateg hrateg Nprep hσ hq hG hcap hgeom
  exact ⟨{
    metricRadius := metricRadius, m := m, M := M, metricRadius_pos := hMetricRadius, m_pos := hm, M_pos := hM
    c := c, c_eq := rfl, c_pos := hc, c_half := hcHalf, c_metric := hcMetric
    sep := sep, sep_eq := rfl, sep_pos := hsep, dmin := dmin, dmin_eq := rfl, dmin_pos := hdmin
    dmax := dmax, dmax_eq := rfl, dmax_pos := hdmax, Rloc := Rloc, Rloc_eq := rfl, Rloc_pos := hRloc
    γ := γ, γ_eq := rfl, γ_pos := hγ, separation_margin := hmargin, Bmax := Bmax, Bmax_eq := rfl, Bmax_pos := hBmax
    e := e, e_pos := he, e_one := he1, e_metric := heMetric', root_U := hRootU, metric := hMetric, diag := hDiag, symmetry := hSym, D_meas := hD
    ε := ε, ε_pos := hε, e_phase := heε, O := O, O_open := hPhase.open_angle, sphere_O := hPhase.sphere_angle
    Ψ := Ψ, Φ := Φ, Φraw := Φraw, phase_eq_raw := hEq, phase_meas := hΦm, phase_smooth := hΦsmooth, phase_norm := hΦnorm, phase_odd := hΦodd
    Ψ_smooth := hPhase.smooth_normalized, Ψ_flat := hPhase.flat_normalized, Ψ_radial := hPhase.radial_normalized, Ψ_odd := hPhase.odd_normalized
    w₀ := w₀, pole := pole, w₀_meas := hPhase.measurable_angle, dir_meas := hDirM, frame_meas := hFrameM
    root_positive := hRoot, root_classification := hClass, rootLip := Lip, rootLip_pos := hLip, root_lipschitz := hLip', root_touch := hRootTouch'
    phase_gap := hGap, reversed_frame := hReverseD, reversed_critical := hReverse
    d₀ := d₀, d₀_pos := hd₀, d₀_one := hd₀₁, Cinv := Cinv, Cinv_nonneg := hCinv, Cgeom := Cgeom, Cgeom_nonneg := hCgeom
    Ncap := Ncap, capPole := capPole, tangent := Tc, words := words, cap := cap, Lchart := Lchart, Md := Md, Md_pos := hMd
    tags_nonempty := hTag, cap_unit := hUnit, cap_smooth := hCap, Lchart_eq := hLchart, cap_support := hSupport, cap_one := hCapOne
    A := hA', MB := MB, MB_nonneg := hMB, εB := εB, εB_pos := hεB, e_B := heB, CB := CB, CB_nonneg := hCB, Ccap := Ccap, Ccap_one := hCcap, B := HB
    Kstat := Kstat, cpos := cpos, cneg := cneg, Bc := Bc, Bc_nonneg := hBc, Ustat := Ustat, Ustat_pos := hUstat
    Tstat := Tstat, Tstat_nonneg := hTstat, far := hFstat, outer := hOuter' },hPhase⟩

end
end Falconer
