import Falconer.ActualLiteralFarPhysicalArrays
import Falconer.ActualLiteralFarSymbolPaidUniform

open Set MeasureTheory Metric Filter
open scoped ENNReal BigOperators ContDiff ComplexConjugate InnerProductSpace
namespace Falconer
noncomputable section
open Classical
set_option maxHeartbeats 2000000
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [FiniteDimensional ℝ E] [HasContDiffBump E] [MeasurableSpace E] [BorelSpace E] {d : ℕ}

/-- Actual far shell payment from the same physical stationary family
and current normalized endpoint jets. The signed support condition
for actual anchored masks automatically restricts coefficient arrays
to genuine child tests. The original phase and distance are unchanged. -/
theorem actualLiteral_far_shell_physical_paid_uniformN
    (n Jstat Jrad Kstat : ℕ) :
    ∃ K≥(0:ℝ),∃ C≥(0:ℝ),∀ {N : ℕ}
      (ctx : ActualLiteralNamedContext E d N) [IsFiniteMeasure ctx.measure]
      [IsFiniteMeasure ((volume:Measure E).toSphere)]
      (hN : 0<N) (hd : (n:ℝ)=(d:ℝ)-1)
      (mProf : ℕ→ℝ) (hModel : ctx.mass=actualDyadicModelMass N mProf)
      (hProfile : ctx.profile=actualDyadicCenteredProfile N d mProf)
      (a₀ t₀ a v i : ℕ)
      (P Q : List (Fin d→Bool)) (hP : P.length=a) (hQ : Q.length=a)
      (sym₁ sym₂ : E×E→ℂ)
      (hwidth : a+100*ctx.q<v) (hv : v≤N) (ha₀ : a₀≤a) (hvt : v≤t₀) (hslack : t₀-v≤ctx.s)
      (hsplit : a<actualDescentSplit ctx.profile ctx.q N ctx.s a₀ t₀ a v)
      (hq : 0<ctx.q) (hs : 1≤ctx.s) (hCf : 1≤ctx.cutoff)
      (hD : Measurable ctx.distance) (hΦ : Measurable ctx.phase)
      (hm₁ : Measurable sym₁) (hm₂ : Measurable sym₂)
      (hmb₁ : ∀ x (w : DirectionSphere E), ‖sym₁ (x,w)‖≤1)
      (hmb₂ : ∀ x (w : DirectionSphere E), ‖sym₂ (x,w)‖≤1)
      (leaves : Finset (FrostmanCube.GridLeaf d N))
      (hclass : ∀ᵐ x ∂ctx.measure,x∈literalCanonicalClassSupport ctx.basis ctx.origin ctx.cube leaves)
      (herr : ℝ) (herr₀ : 0≤herr)
      (hLower : ∀ j≤N,∀ u:bCanonicalOccupiedPrefixes leaves j,
        ENNReal.ofReal (((2:ℝ)^N)^(-mProf j-herr))≤ctx.measure (SuffixParent ctx.basis ctx.origin ctx.cube u.val))
      (hUpper : ∀ j≤N,∀ P : List (Fin d→Bool),P.length=j→
        ctx.measure (SuffixParent ctx.basis ctx.origin ctx.cube P)≤ENNReal.ofReal (((2:ℝ)^N)^(-mProf j+herr)))
      (hPosP:0<ctx.measure.real (SuffixParent ctx.basis ctx.origin ctx.cube P))
      (hPosQ:0<ctx.measure.real (SuffixParent ctx.basis ctx.origin ctx.cube Q))
      (c W Bc Ustat Tstat : ℝ) (hc : (2:ℝ)^(-(ctx.s:ℝ))≤c) (hW : 1≤W) (hBc : 0≤Bc) (hT : 0≤Tstat)
      (hUstat : 4*max 1 Ustat≤(2:ℝ)^(19*ctx.s))
      (hscale : 2*W≤(2:ℝ)^ctx.s*directionTestScale ((2:ℝ)^N) ((ctx.s:ℝ)/N)
        (actualDescentActiveLength ctx.profile ctx.q N a₀ t₀ a))
      (k Kdeg : ℕ) (hKdeg : 2/ctx.cube.side+2*(d:ℝ)≤Kdeg)
      (hdiam : Real.sqrt d*ctx.cube.side≤1)
      (hk : 1≤((k:ℝ)-2*d)*ctx.cube.side)
      (lossPoly η target : ℝ) (hpoly : K*(Bc*Bc)*c^(-(n:ℝ))*(((2*Kdeg+1)^(2*d):ℕ):ℝ)≤((2:ℝ)^N)^lossPoly)
      (hcount : ((N:ℝ)+1)≤((2:ℝ)^N)^η)
      {Ψ : ℝ×(E×E)→ℝ} {U : Set (ℝ×(E×E))}
      (hU : IsOpen U) (hΨ : ContDiffOn ℝ ∞ Ψ U)
      (e : ℝ) (he : 0<e) (O B : Set E) (δ r : ℝ),
      let bsplit := actualDescentSplit ctx.profile ctx.q N ctx.s a₀ t₀ a v
      let Vfreq := (2:ℝ)^v
      let X := SuffixParent ctx.basis ctx.origin ctx.cube P
      let Y := SuffixParent ctx.basis ctx.origin ctx.cube Q
      let Class := literalCanonicalClassSupport ctx.basis ctx.origin ctx.cube leaves
      let Sgeom := closedBall (0:E) (1/10)
      let F : E≃ᵐ E := literalPhysicalNormalize e he.ne'
      let o := suffixCanonicalFloorOrigin ctx.basis ctx.origin ctx.cube
      let h := ctx.cube.side/(2:ℝ)^bsplit
      let c₁ := actualLiteralOccupiedFloorCodes leaves a bsplit P
      let c₂ := actualLiteralOccupiedFloorCodes leaves a bsplit Q
      let α := (volume:Measure E).toSphere
      let Err := Tstat*(2*W)^(n+3)*((2:ℝ)^(-(ctx.s:ℝ)))^(Jstat+1)
      let Ebad := C*Bc*(2:ℝ)^(-((ctx.s:ℝ)*Jrad))*(α univ).toReal+(15/4)*Err*(α univ).toReal
      let Cerr := (15/4)*(Err*α.real univ+(α.real univ+Err)*Err)+Ebad
      ∀ (hError : Cerr*((2:ℝ)^N)^((d:ℝ)+4*herr)≤((2:ℝ)^N)^(-target))
      (hXS : ∀ x∈Class,F x∈Sgeom)
      (hdom : ∀ w∈sphere (0:E) 1,∀ x∈Sgeom,(e,(w,x))∈U)
      (hPhase : ∀ w : DirectionSphere E,∀ x∈Class,ctx.phase (w,x)=e*Ψ (e,(w,F x)))
      (hδ : 0 < δ) (heδ : e∈Ioo (-δ) δ) (hO : IsOpen O) (hB : IsOpen B) (hcB : Convex ℝ B)
      (hOB : ∀ w:E,‖w‖=1→w∈O)
      (hr : closedBall (0:E) r⊆B)
      (hΨfull : ContDiffOn ℝ ∞ Ψ (Ioo (-δ) δ ×ˢ (O×ˢB)))
      (hflat : ∀ q∈O,∀ x∈B,Ψ (0,(q,x))=⟪x,radialNormalize q⟫_ℝ)
      (hClass : ∀ x∈Class,F x∈closedBall (0:E) r)
      (hdiag : ∀ x∈Class,ctx.distance (x,x)=0)
      (Cstat : Set (FixedFrameMorseParameter E))
      (hCstat : ({e}×ˢ retainedCompactSegments (closedBall (0:E) r) (2*r))⊆Cstat)
      (Dstat : FixedFrameMorseParameter E→ℝ)
      (hDstat : ∀ x∈Class,∀ y∈Class,x≠y→ctx.distance (x,y)=Dstat (smoothPatchPhysicalMorseParameter e (y,x)))
      (hcrit : ∀ x∈Class,∀ y∈Class,x≠y→∀ w:E,‖w‖=1→
        let p := smoothPatchPhysicalMorseParameter e (y,x)
        zoomAngularGradient Ψ p.1 ((w,p.2.1),p.2.2)=0→w=(ctx.direction (x,y):E)∨w=-(ctx.direction (x,y):E))
      (cpos cneg : Fin Kstat→FixedFrameMorseParameter E→(E→ℂ)→ℕ→ℂ)
      (hsupport : ∀ k p',p'∈Cstat→∀ A l,∃ w:E,‖w‖=1∧
        zoomAngularGradient Ψ p'.1 ((w,p'.2.1),p'.2.2)=0∧
        (cpos k p' A l≠0→w∈tsupport A)∧(cneg k p' A l≠0→ -w∈tsupport A))
      (hcoef : ∀ p'∈Cstat,∀ A:E→ℂ,ContDiff ℝ ∞ A→
        (∀ w:E,‖w‖=1→∀ k≤Jstat+Jstat,‖iteratedFDeriv ℝ k A w‖≤(2*W)^k)→
        ∀ l k,k≤Jstat→‖cpos l p' A k‖≤Bc*(2*W)^(k+k) ∧ ‖cneg l p' A k‖≤Bc*(2*W)^(k+k))
      (hSmooth₁ : ∀ x,ContDiff ℝ ∞ (fun w:E=>sym₁ (x,w)))
      (hSmooth₂ : ∀ x,ContDiff ℝ ∞ (fun w:E=>sym₂ (x,w)))
      (hJets₁ : ∀ x w:E,‖w‖=1→∀ k≤ max (Jstat+Jstat) (2*(Jstat+1)+n+3),‖iteratedFDeriv ℝ k (fun q:E=>sym₁ (x,q)) w‖≤W^k)
      (hJets₂ : ∀ x w:E,‖w‖=1→∀ k≤ max (Jstat+Jstat) (2*(Jstat+1)+n+3),‖iteratedFDeriv ℝ k (fun q:E=>sym₂ (x,q)) w‖≤W^k)
      (hStatPoly : ∀ p'∈Cstat,0<p'.1→0<p'.2.2.1→∀ A:E→ℂ,ContDiff ℝ ∞ A→∀ R q:ℝ,
        0<R→4*max 1 Ustat≤R*Dstat p'→0≤q→4*(2*W)^2/(R*Dstat p')≤q→
        (∀ w:E,‖w‖=1→∀ k≤2*(Jstat+1)+n+3,‖iteratedFDeriv ℝ k A w‖≤(2*W)^k)→
        ∀ t∈Icc (1/4:ℝ) 4,
        ‖(∫ w : DirectionSphere E,realPhaseExp (R*t*(p'.1*p'.2.2.1)) (zoomInversePhase Ψ p' w)*A w
            ∂(volume:Measure E).toSphere)-
         ∑ l:FarStationaryIndex Kstat Jstat,farStationaryTerm n (farStationaryOrder l) R (Dstat p')
           (farStationarySign l) t (farStationaryCoeff (fun l k=>cpos l p' A k) (fun l k=>cneg l p' A k) l)‖≤Tstat*(2*W)^(n+3)*q^(Jstat+1))
      (hTest : ∀ b≤N,∀ P' Q' : List (Fin d→Bool), MeasurableSet (actualSuffixTestRelation ctx.profile ctx.q b v (i+1) ctx.tests
        (suffixParentLeaf ctx.basis ctx.origin ctx.cube P' N) (suffixParentLeaf ctx.basis ctx.origin ctx.cube Q' N) (ctx.directionOn P' Q')))
      (hSupport₁ : ∀ b≤N,a<b→∀ P' Q' : List (Fin d→Bool),
        ∀ xy : SuffixParent ctx.basis ctx.origin ctx.cube P'×SuffixParent ctx.basis ctx.origin ctx.cube Q',
        ((ctx.directionOn P' Q' xy:E)∈tsupport (fun w:E=>sym₁ (xy.1,w)*conj (sym₁ (xy.2,w)))∨
          (-ctx.directionOn P' Q' xy:E)∈tsupport (fun w:E=>sym₁ (xy.1,w)*conj (sym₁ (xy.2,w))))→xy∈actualSuffixTestRelation ctx.profile ctx.q b v (i+1) ctx.tests
          (suffixParentLeaf ctx.basis ctx.origin ctx.cube P' N) (suffixParentLeaf ctx.basis ctx.origin ctx.cube Q' N) (ctx.directionOn P' Q'))
      (hSupport₂ : ∀ b≤N,a<b→∀ P' Q' : List (Fin d→Bool),
        ∀ xy : SuffixParent ctx.basis ctx.origin ctx.cube P'×SuffixParent ctx.basis ctx.origin ctx.cube Q',
        ((ctx.directionOn P' Q' xy:E)∈tsupport (fun w:E=>sym₂ (xy.1,w)*conj (sym₂ (xy.2,w)))∨
          (-ctx.directionOn P' Q' xy:E)∈tsupport (fun w:E=>sym₂ (xy.1,w)*conj (sym₂ (xy.2,w))))→xy∈actualSuffixTestRelation ctx.profile ctx.q b v (i+1) ctx.tests
          (suffixParentLeaf ctx.basis ctx.origin ctx.cube P' N) (suffixParentLeaf ctx.basis ctx.origin ctx.cube Q' N) (ctx.directionOn P' Q'))
      (hmetric : ∀ x∈Class,∀ y∈Class,4*c*dist x y≤ctx.distance (x,y))
      (hphasegap : ∀ x∈Class,∀ y∈Class,∀ w:DirectionSphere E,|ctx.phase (w,x)-ctx.phase (w,y)|≤ctx.distance (x,y))
      (good : List (Fin d→Bool)→List (Fin d→Bool)→Prop)
      (hgood : ∀ b≤N,a<b→b<v→∀ (P' Q' : List (Fin d→Bool)), P'.length=b→Q'.length=b→
        ((P'.take a=P ∧ Q'.take a=P)∨(P'.take a=Q ∧ Q'.take a=Q))→
        (∃ p:E×E,p.1∈SuffixParent ctx.basis ctx.origin ctx.cube P'∩Class ∧
          p.2∈SuffixParent ctx.basis ctx.origin ctx.cube Q'∩Class ∧ c/(2:ℝ)^b≤ctx.distance p)→
        (∃ p:E×E,p.1∈SuffixParent ctx.basis ctx.origin ctx.cube P'∧p.2∈SuffixParent ctx.basis ctx.origin ctx.cube Q'∧dist p.1 p.2≤(2/ctx.cube.side)*(ctx.cube.side/(2:ℝ)^b))→ good P' Q'),
      let ρ := actualGraphParameterMeasure (α.prod α)
      let Cgraph := fun (j : NearShellGridPair d) z => actualGraphChild Ψ e Vfreq
        (shellGraphCellMeasure Sgeom F ctx.measure (nearShellCell ctx.basis o h X j.1))
        (shellGraphCellMeasure Sgeom F ctx.measure (nearShellCell ctx.basis o h Y j.2))
        (shellGraphCellSymbol Sgeom F sym₁) (shellGraphCellSymbol Sgeom F sym₂) z/
          ((ctx.mass bsplit*ctx.mass bsplit:ℝ):ℂ)
      ∃ j∈Finset.Icc a bsplit,∃ Z≥(0:ℝ),
        (Z=0∨∃ P' Q' : List (Fin d→Bool),
          P'.length=actualFarBandChildDepth a j ∧ Q'.length=actualFarBandChildDepth a j ∧
          good P' Q' ∧ ((P'.take a=P∧Q'.take a=P)∨(P'.take a=Q∧Q'.take a=Q)) ∧
          Z=ctx.positiveEnergy (actualFarBandChildDepth a j) v (i+1) P' Q') ∧
        (Vfreq/(2:ℝ)^a)^d*((ctx.mass bsplit*ctx.mass bsplit)/(ctx.mass a*ctx.mass a))^2*
            ‖∫ z,farShellTerm ctx.basis o o h k c₁ c₂ (fun j=>Cgraph j z) ∂ρ‖ ≤
          ((2:ℝ)^N)^(-2*(ctx.profile (actualFarBandChildDepth a j)-ctx.profile a)+(2*herr+2*herr+lossPoly)+η)*Z+
            ((2:ℝ)^N)^(-target) := by
  obtain ⟨K,hK,C,hC,HK⟩ := actualLiteral_far_shell_symbols_paid_uniformN (E:=E) (d:=d) n Jstat Jrad
    (@farStationaryOrder Kstat Jstat) (@farStationaryOrder Kstat Jstat)
  refine ⟨K,hK,C,hC,?_⟩
  intro N ctx _ _ hN hd mProf hModel hProfile a₀ t₀ a v i P Q hP hQ sym₁ sym₂ hwidth hv ha₀ hvt hslack hsplit hq hs hCf hD hΦ hm₁ hm₂ hmb₁ hmb₂ leaves hclass
    herr herr₀ hLower hUpper hPosP hPosQ c W Bc Ustat Tstat hc hW hBc hT hUstat hscale k Kdeg hKdeg hdiam hk lossPoly η target hpoly hcount Ψ U hU hΨ e he O B δ r
  dsimp only
  intro hError hXS hdom hPhase hδ heδ hO hB hcB hOB hr hΨfull hflat hClass hdiag Cstat hCstat Dstat hDstat hcrit cpos cneg hsupport hcoef hSmooth₁ hSmooth₂ hJets₁ hJets₂ hStatPoly hTest hSupport₁ hSupport₂ hmetric hphasegap good hgood
  let Class := literalCanonicalClassSupport ctx.basis ctx.origin ctx.cube leaves
  let F : E≃ᵐ E := literalPhysicalNormalize e he.ne'
  have hF := literalPhysicalNormalize_exact (E:=E) e he.ne'
  obtain ⟨A₁,hA₁,hCoeff₁,hApprox₁⟩ := actualLiteralFar_physical_symbol_arrays ctx a₀ t₀ a i n Jstat Kstat sym₁ Class
    hδ he heδ hO hB hcB hOB hr hΨfull hflat F hF hClass hPhase hdiag Cstat hCstat Dstat hDstat hcrit cpos cneg hsupport
    Bc W Tstat Ustat hBc hW hcoef hSmooth₁ hJets₁ hStatPoly
  obtain ⟨A₂,hA₂,hCoeff₂,hApprox₂⟩ := actualLiteralFar_physical_symbol_arrays ctx a₀ t₀ a i n Jstat Kstat sym₂ Class
    hδ he heδ hO hB hcB hOB hr hΨfull hflat F hF hClass hPhase hdiag Cstat hCstat Dstat hDstat hcrit cpos cneg hsupport
    Bc W Tstat Ustat hBc hW hcoef hSmooth₂ hJets₂ hStatPoly
  exact HK ctx hN hd mProf hModel hProfile a₀ t₀ a v i P Q hP hQ sym₁ sym₂ hwidth hv ha₀ hvt hslack hsplit hq hs hCf hD hΦ hm₁ hm₂ hmb₁ hmb₂ leaves hclass
    herr herr₀ hLower hUpper hPosP hPosQ c (2*W) Bc Ustat Tstat hc (by linarith) hBc hT hUstat hscale
    farStationarySign farStationarySign A₁ A₂ farStationarySign_cases farStationarySign_cases
    k Kdeg hKdeg hdiam hk lossPoly η target hpoly hcount hU hΨ e he hError hXS hdom hPhase hTest
    (fun b hb hab P' Q' xy hx=>hSupport₁ b hb hab P' Q' xy (hA₁ (xy.1,xy.2) hx))
    (fun b hb hab P' Q' xy hx=>hSupport₂ b hb hab P' Q' xy (hA₂ (xy.1,xy.2) hx))
    hCoeff₁ hCoeff₂ hmetric hphasegap
    (fun x hx y hy hd hfreq hcontr=>hApprox₁ x hx y hy hd ((2:ℝ)^v) ((2:ℝ)^(-(ctx.s:ℝ))) (by positivity) hfreq (by positivity) hcontr)
    (fun x hx y hy hd hfreq hcontr=>hApprox₂ x hx y hy hd ((2:ℝ)^v) ((2:ℝ)^(-(ctx.s:ℝ))) (by positivity) hfreq (by positivity) hcontr)
    good hgood
end
end Falconer
