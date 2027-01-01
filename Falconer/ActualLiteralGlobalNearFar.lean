import Falconer.ActualLiteralFarPhysicalPaid
import Falconer.ActualLiteralFarEndpointReady
import Falconer.ActualLiteralNearFarGlobalGood
import Falconer.ActualLiteralLiftedNearFarLocal
import Falconer.ActualLiteralRawNearFarLocal

open Set MeasureTheory Metric Filter
open scoped ENNReal BigOperators ContDiff ComplexConjugate InnerProductSpace
namespace Falconer
noncomputable section
open Classical
set_option maxHeartbeats 3000000
variable {E V : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [FiniteDimensional ℝ E] [HasContDiffBump E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] [SecondCountableTopology V] {d : ℕ}

/-- Both actual angular constructors satisfy the near-or-far local
witness rule on the literal global good state family. The current
endpoint jet scale is chosen internally, the fixed physical
stationary family supplies actual coefficient arrays, and the
selected far child automatically has positive original mass and
full physical separation at its own depth. -/
theorem actualLiteral_global_near_far_uniformN
    (dim n Jstat Jrad Kstat mOrder Ncap : ℕ)
    [Fact (Module.finrank ℝ E=dim+1)] [IsFiniteMeasure ((volume:Measure E).toSphere)]
    (ηchart : Fin Ncap→E→ℝ) (hη : ∀ k,ContDiff ℝ ∞ (ηchart k)) (hηc : ∀ k,HasCompactSupport (ηchart k))
    (Lchart : Fin Ncap→(ℝ×V)≃L[ℝ] E) (pole : Fin Ncap→E) (T : Fin Ncap→V→ₗᵢ[ℝ] E)
    (hpole : ∀ k,‖pole k‖=1) (ho : ∀ k z,@inner ℝ E _ (pole k) (T k z)=0)
    (hL : ∀ k (t:ℝ) (z:V),Lchart k (t,z)=t • pole k+T k z)
    (hηsupp : ∀ k,tsupport (ηchart k)⊆{q | 0<((Lchart k).symm q).1}) :
    ∃ K≥(0:ℝ),∃ C≥(0:ℝ),∃ Cmask≥(1:ℝ),∃ Camp≥(1:ℝ),∃ Cword≥(0:ℝ),
      ∀ (globalMask globalAmp c σ₀ : ℝ),Cmask≤globalMask→Camp≤globalAmp→0<c→c≤1/2→0<σ₀→
      ∃ N₀ : ℕ,∀ {N : ℕ},N≥N₀→0<N→∀ (ctx : ActualLiteralNamedContext E d N) [IsFiniteMeasure ctx.measure]
      (hd : (n:ℝ)=(d:ℝ)-1)
      (mProf : ℕ→ℝ) (hModel : ctx.mass=actualDyadicModelMass N mProf)
      (hProfile : ctx.profile=actualDyadicCenteredProfile N d mProf)
      (base a₀ t₀ a v i : ℕ) (P Q : List (Fin d→Bool)) (hP : P.length=a) (hQ : Q.length=a)
      (hwidth : a+100*ctx.q<v) (hv : v≤N) (ha₀ : a₀≤a) (hvt : v≤t₀) (hslack : t₀-v≤ctx.s)
      (hsplit : a<actualDescentSplit ctx.profile ctx.q N ctx.s a₀ t₀ a v)
      (hq : 0<ctx.q) (hs : 1≤ctx.s) (hs₀:σ₀*(N:ℝ)≤ctx.s) (hCf : 1≤ctx.cutoff)
      (hD : Measurable ctx.distance) (hΦ : Measurable ctx.phase)
      (leaves : Finset (FrostmanCube.GridLeaf d N))
      (hclass : ∀ᵐ x ∂ctx.measure,x∈literalCanonicalClassSupport ctx.basis ctx.origin ctx.cube leaves)
      (err : ℝ) (herr : 0≤err)
      (hLower : ∀ j≤N,∀ u:bCanonicalOccupiedPrefixes leaves j,
        ENNReal.ofReal (((2:ℝ)^N)^(-mProf j-err))≤ctx.measure (SuffixParent ctx.basis ctx.origin ctx.cube u.val))
      (hUpper : ∀ j≤N,∀ P : List (Fin d→Bool),P.length=j→
        ctx.measure (SuffixParent ctx.basis ctx.origin ctx.cube P)≤ENNReal.ofReal (((2:ℝ)^N)^(-mProf j+err)))
      (hRadius : ∀ j,ctx.tests.radius j=suffixProjectionRadius ((2:ℝ)^N) ((ctx.s:ℝ)/N) c j)
      (Bc Ustat Tstat : ℝ) (hcN : (2:ℝ)^(-(ctx.s:ℝ))≤c) (hBc : 0≤Bc) (hT : 0≤Tstat)
      (hUstat : 4*max 1 Ustat≤(2:ℝ)^(19*ctx.s))
      (k Kdeg : ℕ) (hKdeg : 2/ctx.cube.side+2*(d:ℝ)≤Kdeg)
      (hdiam : Real.sqrt d*ctx.cube.side≤1)
      (hk : 1≤((k:ℝ)-2*d)*ctx.cube.side)
      (lossPoly ζ target common expensive branchLoss : ℝ)
      (hpoly : K*(Bc*Bc)*c^(-(n:ℝ))*(((2*Kdeg+1)^(2*d):ℕ):ℝ)≤((2:ℝ)^N)^lossPoly)
      (hcount : ((N:ℝ)+1)≤((2:ℝ)^N)^ζ)
      {Ψ : ℝ×(E×E)→ℝ} {U : Set (ℝ×(E×E))}
      (hU : IsOpen U) (hΨ : ContDiffOn ℝ ∞ Ψ U)
      (e : ℝ) (he : 0<e) (O B : Set E) (δ r : ℝ),
      let R := (2:ℝ)^N
      let σ := (ctx.s:ℝ)/N
      let Class := literalCanonicalClassSupport ctx.basis ctx.origin ctx.cube leaves
      let Sgeom := closedBall (0:E) (1/10)
      let F : E≃ᵐ E := literalPhysicalNormalize e he.ne'
      let α := (volume:Measure E).toSphere
      let J := max (Jstat+Jstat) (2*(Jstat+1)+n+3)
      ∀ (hError : ∀ W≥(1:ℝ),2*W≤R→
        let Err := Tstat*(2*W)^(n+3)*((2:ℝ)^(-(ctx.s:ℝ)))^(Jstat+1)
        let Ebad := C*Bc*(2:ℝ)^(-((ctx.s:ℝ)*Jrad))*(α univ).toReal+(15/4)*Err*(α univ).toReal
        let Cerr := (15/4)*(Err*α.real univ+(α.real univ+Err)*Err)+Ebad
        Cerr*R^((d:ℝ)+4*err)≤R^(-target))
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
      (hcoef : ∀ W≥(1:ℝ),∀ p'∈Cstat,∀ A:E→ℂ,ContDiff ℝ ∞ A→
        (∀ w:E,‖w‖=1→∀ k≤Jstat+Jstat,‖iteratedFDeriv ℝ k A w‖≤(2*W)^k)→
        ∀ l k,k≤Jstat→‖cpos l p' A k‖≤Bc*(2*W)^(k+k) ∧ ‖cneg l p' A k‖≤Bc*(2*W)^(k+k))
      (hStatPoly : ∀ W≥(1:ℝ),∀ p'∈Cstat,0<p'.1→0<p'.2.2.1→∀ A:E→ℂ,ContDiff ℝ ∞ A→∀ Vfreq q:ℝ,
        0<Vfreq→4*max 1 Ustat≤Vfreq*Dstat p'→0≤q→4*(2*W)^2/(Vfreq*Dstat p')≤q→
        (∀ w:E,‖w‖=1→∀ k≤2*(Jstat+1)+n+3,‖iteratedFDeriv ℝ k A w‖≤(2*W)^k)→
        ∀ t∈Icc (1/4:ℝ) 4,
        ‖(∫ w : DirectionSphere E,realPhaseExp (Vfreq*t*(p'.1*p'.2.2.1)) (zoomInversePhase Ψ p' w)*A w
            ∂(volume:Measure E).toSphere)-
         ∑ l:FarStationaryIndex Kstat Jstat,farStationaryTerm n (farStationaryOrder l) Vfreq (Dstat p')
           (farStationarySign l) t (farStationaryCoeff (fun l k=>cpos l p' A k) (fun l k=>cneg l p' A k) l)‖≤Tstat*(2*W)^(n+3)*q^(Jstat+1))
      (hTest : ∀ b≤N,∀ P' Q' : List (Fin d→Bool), MeasurableSet (actualSuffixTestRelation ctx.profile ctx.q b v (i+1) ctx.tests
        (suffixParentLeaf ctx.basis ctx.origin ctx.cube P' N) (suffixParentLeaf ctx.basis ctx.origin ctx.cube Q' N) (ctx.directionOn P' Q')))
      (hmetric : ∀ x∈Class,∀ y∈Class,4*c*dist x y≤ctx.distance (x,y))
      (hphasegap : ∀ x∈Class,∀ y∈Class,∀ w:DirectionSphere E,|ctx.phase (w,x)-ctx.phase (w,y)|≤ctx.distance (x,y))
      (Z : Set E) (hRoot : suffixPhysicalCube ctx.basis ctx.origin ctx.cube⊆Z)
      (m M sep dmin dmax : ℝ) (hm : 0 < m) (hM : 0 < M)
      (hDiamSmall : 2*Real.sqrt d*ctx.cube.side≤c/(2*M))
      (hMetricRoot : ∀ x∈Z,∀ y∈Z,m*dist x y≤ctx.distance (x,y) ∧ ctx.distance (x,y)≤M*dist x y)
      (hSep : sep≤c/(2*M)) (hMin : dmin≤ m*c/(2*M)) (hMax : M*(2+2*Real.sqrt d*ctx.cube.side)≤dmax)
      (hRawPoly : (((2*k+1:ℕ)^(2*d):ℕ):ℝ)≤R^σ)
      (hLiftPoly : ((((2*k+1:ℕ)^(2*d):ℕ):ℝ)*((2:ℝ)^mOrder*(2:ℝ)^mOrder)^2*(Cword*Cword)^2≤R^σ))
      (hLossF : 0≤(2*err+2*err+lossPoly)+ζ) (hbranch : 0≤branchLoss) (htwo : 2≤R^branchLoss)
      (hCostN : 2*err+2*err+σ+branchLoss≤common+expensive)
      (hCostF : (2*err+2*err+lossPoly)+ζ+branchLoss≤common+expensive),
      let good := ActualLiteralGlobalGood ctx base sep dmin dmax globalMask globalAmp c mOrder Ncap ηchart Lchart pole T
      let errPay := R^(-target)
      (∀ (m₁ m₂ : E→ℂ) (hParent : good (.raw (.angular a₀ t₀ a v i P Q m₁ m₂))),
        let x : ActualLiteralAdmissible E V d good :=
          ⟨.raw (.angular a₀ t₀ a v i P Q m₁ m₂),⟨hP,hQ,show a≤v by omega⟩,hParent⟩
        Nonempty (ActualLiteralLocalWitness ctx good R errPay common expensive x)) ∧
      (∀ (u w : ActualLiteralLiftedEndpoint E V) (hParent : good (.lifted a₀ t₀ a v i P Q u w)),
        let x : ActualLiteralAdmissible E V d good :=
          ⟨.lifted a₀ t₀ a v i P Q u w,⟨hP,hQ,show a≤v by omega⟩,hParent⟩
        Nonempty (ActualLiteralLocalWitness ctx good R errPay common expensive x)) := by
  let J := max (Jstat+Jstat) (2*(Jstat+1)+n+3)
  obtain ⟨K,hK,C,hC,HF⟩ := actualLiteral_far_shell_physical_paid_uniformN (E:=E) (d:=d) n Jstat Jrad Kstat
  obtain ⟨CM₁,hCM₁,CA₁,hCA₁,HL⟩ := actualLiteral_lifted_far_ready_uniformN (E:=E) (V:=V) (d:=d) dim J mOrder Ncap ηchart hη hηc Lchart pole T hpole ho hL hηsupp
  obtain ⟨CM₂,hCM₂,HR⟩ := actualLiteral_raw_far_ready_uniformN (E:=E) (d:=d) dim J
  obtain ⟨CM₃,hCM₃,CA₃,hCA₃,Cword,hCW,HnearL⟩ := actualLiteral_lifted_near_far_local_uniformN (E:=E) (V:=V) (d:=d)
    dim J mOrder Ncap ηchart hη hηc Lchart pole T hpole ho hηsupp
  let Cmask := max CM₁ (max CM₂ CM₃)
  let Camp := max CA₁ CA₃
  refine ⟨K,hK,C,hC,Cmask,hCM₁.trans (le_max_left _ _),Camp,hCA₁.trans (le_max_left _ _),Cword,hCW,?_⟩
  intro globalMask globalAmp c σ₀ hGMask hGAmp hc hc₁ hσ₀
  obtain ⟨NL,HL'⟩ := HL globalMask globalAmp c σ₀ ((le_max_left _ _).trans hGMask) ((le_max_left _ _).trans hGAmp) hc hc₁ hσ₀
  obtain ⟨NR,HR'⟩ := HR globalMask c σ₀ ((le_max_left _ _).trans ((le_max_right _ _).trans hGMask)) hc hc₁ hσ₀
  refine ⟨max NL NR,?_⟩
  intro N hN₀ hN ctx _ hd mProf hModel hProfile base a₀ t₀ a v i P Q hP hQ hwidth hv ha₀ hvt hslack hsplit hq hs hs₀ hCf hD hΦ leaves hclass
    err herr hLower hUpper hRadius Bc Ustat Tstat hcN hBc hT hUstat k Kdeg hKdeg hdiam hk lossPoly ζ target common expensive branchLoss hpoly hcount Ψ U hU hΨ e he O B δ r
  dsimp only
  intro hError hXS hdom hPhase hδ heδ hO hB hcB hOB hr hΨfull hflat hClass hdiag Cstat hCstat Dstat hDstat hcrit cpos cneg hsupport hcoef hStatPoly hTest hmetric hphasegap Z hRoot m M sep dmin dmax hm hM hDiamSmall hMetricRoot hSep hMin hMax hRawPoly hLiftPoly hLossF hbranch htwo hCostN hCostF
  let R := (2:ℝ)^N
  let good := ActualLiteralGlobalGood ctx base sep dmin dmax globalMask globalAmp c mOrder Ncap ηchart Lchart pole T
  let b := actualDescentSplit ctx.profile ctx.q N ctx.s a₀ t₀ a v
  let Class := literalCanonicalClassSupport ctx.basis ctx.origin ctx.cube leaves
  let Sgeom := closedBall (0:E) (1/10)
  let F : E≃ᵐ E := literalPhysicalNormalize e he.ne'
  let o := suffixCanonicalFloorOrigin ctx.basis ctx.origin ctx.cube
  let h := ctx.cube.side/(2:ℝ)^b
  let c₁ := actualLiteralOccupiedFloorCodes leaves a b P
  let c₂ := actualLiteralOccupiedFloorCodes leaves a b Q
  let X := SuffixParent ctx.basis ctx.origin ctx.cube P
  let Y := SuffixParent ctx.basis ctx.origin ctx.cube Q
  let α := (volume:Measure E).toSphere
  let ρ := actualGraphParameterMeasure (α.prod α)
  let Far := fun sym₁ sym₂ : E×E→ℂ=>
    let Cgraph := fun (j : NearShellGridPair d) z=>actualGraphChild Ψ e ((2:ℝ)^v)
      (shellGraphCellMeasure Sgeom F ctx.measure (nearShellCell ctx.basis o h X j.1))
      (shellGraphCellMeasure Sgeom F ctx.measure (nearShellCell ctx.basis o h Y j.2))
      (shellGraphCellSymbol Sgeom F sym₁) (shellGraphCellSymbol Sgeom F sym₂) z/((ctx.mass b*ctx.mass b:ℝ):ℂ)
    (((2:ℝ)^v)/(2:ℝ)^a)^d*((ctx.mass b*ctx.mass b)/(ctx.mass a*ctx.mass a))^2*‖∫ z,farShellTerm ctx.basis o o h k c₁ c₂ (fun j=>Cgraph j z) ∂ρ‖
  let lossFar := (2*err+2*err+lossPoly)+ζ
  have hFar (x : ActualLiteralFullState E V d) (hxframe:x.frame=.angular a₀ t₀ a v i) (hParent:good x)
      (hPosP : 0<ctx.measure.real X) (hPosQ : 0<ctx.measure.real Y)
      (sym₁ sym₂ : E×E→ℂ) (W : ℝ) (hW : 1≤W)
      (hScale : 2*W≤(2:ℝ)^ctx.s*directionTestScale R ((ctx.s:ℝ)/N) (actualDescentActiveLength ctx.profile ctx.q N a₀ t₀ a))
      (hWN : 2*W≤R)
      (hReady₁ : ActualLiteralFarEndpointReady ctx a v i J W sym₁)
      (hReady₂ : ActualLiteralFarEndpointReady ctx a v i J W sym₂) :
      ∃ j∈Finset.Icc a b,∃ Z≥(0:ℝ),
        (Z=0∨∃ P' Q' : List (Fin d→Bool),
          P'.length=actualFarBandChildDepth a j ∧ Q'.length=actualFarBandChildDepth a j ∧
          good (.raw (.positive (actualFarBandChildDepth a j) v (i+1) P' Q')) ∧
          Z=ctx.positiveEnergy (actualFarBandChildDepth a j) v (i+1) P' Q') ∧
        Far sym₁ sym₂≤R^(-2*(ctx.profile (actualFarBandChildDepth a j)-ctx.profile a)+lossFar)*Z+R^(-target) := by
    let gd := fun P' Q' : List (Fin d→Bool)=>good (.raw (.positive P'.length v (i+1) P' Q'))
    have hgd : ∀ b'≤N,a<b'→b'<v→∀ (P' Q' : List (Fin d→Bool)), P'.length=b'→Q'.length=b'→
        ((P'.take a=P ∧ Q'.take a=P)∨(P'.take a=Q ∧ Q'.take a=Q))→
        (∃ p:E×E,p.1∈SuffixParent ctx.basis ctx.origin ctx.cube P'∩Class ∧
          p.2∈SuffixParent ctx.basis ctx.origin ctx.cube Q'∩Class ∧ c/(2:ℝ)^b'≤ctx.distance p)→
        (∃ p:E×E,p.1∈SuffixParent ctx.basis ctx.origin ctx.cube P'∧p.2∈SuffixParent ctx.basis ctx.origin ctx.cube Q'∧dist p.1 p.2≤(2/ctx.cube.side)*(ctx.cube.side/(2:ℝ)^b'))→ gd P' Q' := by
      intro b' hb' hab' hbv' P' Q' hP' hQ' hp hAc hClose
      have H := actualLiteralGlobalGood_far ctx base sep dmin dmax globalMask globalAmp c mOrder Ncap ηchart Lchart pole T a₀ t₀ a v i x hxframe hParent
        hq (by omega) hwidth hv ha₀ hvt hslack hsplit leaves mProf err hLower Z hRoot m M hc hm hM hDiamSmall hMetricRoot hSep hMin hMax
        b' hb' hab' hbv' P' Q' hP' hQ' hAc hClose
      simpa [gd,hP'] using H
    obtain ⟨j,hj,Z',hZ',hChoice,hBound⟩ := HF ctx hN hd mProf hModel hProfile a₀ t₀ a v i P Q hP hQ sym₁ sym₂
      hwidth hv ha₀ hvt hslack hsplit hq hs hCf hD hΦ hReady₁.measurable_sym hReady₂.measurable_sym hReady₁.sphere_bound hReady₂.sphere_bound
      leaves hclass err herr hLower hUpper hPosP hPosQ c W Bc Ustat Tstat hcN hW hBc hT hUstat hScale k Kdeg hKdeg hdiam hk lossPoly ζ target hpoly hcount
      hU hΨ e he O B δ r (hError W hW hWN) hXS hdom hPhase hδ heδ hO hB hcB hOB hr hΨfull hflat hClass hdiag Cstat hCstat Dstat hDstat hcrit
      cpos cneg hsupport (hcoef W hW) hReady₁.smooth_sym hReady₂.smooth_sym hReady₁.jets hReady₂.jets (hStatPoly W hW) hTest
      hReady₁.signed_support hReady₂.signed_support hmetric hphasegap gd hgd
    refine ⟨j,hj,Z',hZ',?_,?_⟩
    rcases hChoice with hzero|⟨P',Q',hP',hQ',hg,_,hZ⟩
    · exact Or.inl hzero
    · exact Or.inr ⟨P',Q',hP',hQ',by simpa [gd,hP'] using hg,hZ⟩
    · simpa [Far,R,b,X,Y,o,h,c₁,c₂,Sgeom,F,α,ρ,lossFar,add_assoc] using hBound
  constructor
  · intro m₁ m₂ hParent
    obtain ⟨hm₁,hm₂,hb₁,hb₂⟩ := hParent.2.2.2.2
    obtain ⟨W,hW,hScale,hWN,hReady₁,hReady₂⟩ := HR' ((le_max_right _ _).trans hN₀) hN ctx a₀ t₀ a v i hq ha₀ hvt hv hs₀ hsplit hRadius m₁ m₂ hm₁ hm₂ hb₁ hb₂
    have hFar' := hFar (.raw (.angular a₀ t₀ a v i P Q m₁ m₂)) rfl hParent hParent.2.2.1 hParent.2.2.2.1
      (ctx.angularSymbol a₀ t₀ a i m₁) (ctx.angularSymbol a₀ t₀ a i m₂) W hW hScale hWN hReady₁ hReady₂
    exact actualLiteral_raw_near_far_local_uniformN (V:=V) ctx hN mProf hModel hProfile hU hΨ e he leaves hclass hXS hdom hΦ hPhase err herr hLower hUpper
      a₀ t₀ a v i P Q m₁ m₂ hm₁ hm₂ hb₁ hb₂ hP hQ hwidth hv ha₀ hvt hslack hsplit hParent.2.2.1 hParent.2.2.2.1
      k good (R^(-target)) common expensive lossFar branchLoss hRawPoly hs hParent
      (fun P' Q' _ _ _ _ hP' hQ'=>actualLiteralGlobalGood_near_raw ctx base sep dmin dmax globalMask globalAmp c mOrder Ncap ηchart Lchart pole T a₀ t₀ a v i P Q m₁ m₂ hParent hq (by omega) hwidth hv ha₀ hvt hslack hsplit P' Q' hP' hQ')
      hLossF hbranch htwo hCostN hCostF hFar'
  · intro u w hParent
    have hAdm := hParent.2.2.2.2
    obtain ⟨W,hW,hScale,hWN,hReady₁,hReady₂⟩ := HL' ((le_max_left _ _).trans hN₀) hN ctx a₀ t₀ a v i hq ha₀ hvt hv hs₀ hsplit hRadius u w hAdm
    have hFar' := hFar (.lifted a₀ t₀ a v i P Q u w) rfl hParent hParent.2.2.1 hParent.2.2.2.1
      (u.symbol ctx a₀ t₀ a i) (w.symbol ctx a₀ t₀ a i) W hW hScale hWN hReady₁ hReady₂
    exact HnearL ctx hN mProf hModel hProfile hU hΨ e he leaves hclass hXS hdom hΦ hPhase c globalMask globalAmp err hc hc₁ herr
      ((le_max_right _ _).trans ((le_max_right _ _).trans hGMask)) ((le_max_right _ _).trans hGAmp) hRadius hLower hUpper a₀ t₀ a v i P Q u w hP hQ hwidth hv ha₀ hvt hslack hsplit
      hParent.2.2.1 hParent.2.2.2.1 hAdm k good (R^(-target)) common expensive lossFar branchLoss hLiftPoly hs hParent
      (fun P' Q' iu iw _ _ _ _ hP' hQ' hAdm'=>actualLiteralGlobalGood_near_lifted ctx base sep dmin dmax globalMask globalAmp c mOrder Ncap ηchart Lchart pole T
        a₀ t₀ a v i P Q u w hParent hq (by omega) hwidth hv ha₀ hvt hslack hsplit P' Q' (u.childWord iu) (w.childWord iw) hP' hQ' hAdm')
      hLossF hbranch htwo hCostN hCostF hFar'
end
end Falconer
