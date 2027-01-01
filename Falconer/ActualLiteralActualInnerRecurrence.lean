import Falconer.ActualLiteralGlobalHighLowEnvelope
import Falconer.ActualLiteralGlobalNearFar
import Falconer.ActualLiteralSuffixGlobalWitness
import Falconer.ActualLiteralRawDirectGlobalWitness
import Falconer.ActualLiteralLiftedDirectGlobalWitness
import Falconer.ActualLiteralGlobalEnergyExact
import Falconer.ActualLiteralGlobalSphereLarge
import Falconer.ActualLiteralGlobalSixDispatch
import Falconer.ActualLiteralSuffixRelationMeasurable
open Set MeasureTheory Metric Filter
open scoped ContDiff ENNReal BigOperators RealInnerProductSpace InnerProductSpace
namespace Falconer
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 10000
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E] [HasContDiffBump E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E]
  [MeasurableSpace (ShellPairSpace E)] [BorelSpace (ShellPairSpace E)]
  [HasContDiffBump (FixedFrameMorseParameter E)] {N : ℕ}

/-- The concrete literal lifted direct frame: all original class
path, same-phase, model, mask, dyadic geometry and loss inputs
are named. The selected child is a true original path pair and
remaining inherited words, not a separately assigned H. -/
theorem actualLiteral_actual_inner_recurrence (n j J mOrder Jstat Jrad Kstat : ℕ)
    [Fact (Module.finrank ℝ E=n+2)] [IsFiniteMeasure ((volume : Measure E).toSphere)]
    {Ψ : ℝ×(E×E)→ℝ} {U : Set (ℝ×(E×E))} (hU : IsOpen U) (hΨ : ContDiffOn ℝ ∞ Ψ U)
    (εA MB εB CB Ccap : ℝ) (hMB : 0≤ MB) (hCB : 0≤ CB) (hCcap : 0≤ Ccap)
    (HB : ActualBRuleOnACollar n J Ψ εA MB εB CB Ccap)
    (Ncap : ℕ) (η : Fin Ncap→E→ℝ) (hη : ∀ k,ContDiff ℝ ∞ (η k)) (hηc : ∀ k,HasCompactSupport (η k))
    (Lchart : Fin Ncap→(ℝ×EuclideanSpace ℝ (Fin (n+1)))≃L[ℝ] E) (pole : Fin Ncap→E) (T : Fin Ncap→EuclideanSpace ℝ (Fin (n+1))→ₗᵢ[ℝ] E)
    (hpole : ∀ k,‖pole k‖=1) (ho : ∀ k z,@inner ℝ E _ (pole k) (T k z)=0)
    (hLchart : ∀ k t z,Lchart k (t,z)=t • pole k+T k z)
    (hηsupp : ∀ k,tsupport (η k)⊆{q | 0<((Lchart k).symm q).1})
    (S : Fin Ncap→ℕ→Finset (ZoomInverseWord (EuclideanSpace ℝ (Fin (n+1)))))
    [Nonempty (ShellWordTag S (j+1))]
    (hWords : ∀ tag : ShellWordTag S (j+1),
      ((endpointWordSplits tag.2.2.1.1.toList)[tag.2.2.2]).1.length ≤ mOrder ∧
      ((endpointWordSplits tag.2.2.1.1.toList)[tag.2.2.2]).2.length ≤ mOrder)
    (d₀ Cinv Cgeom Md : ℝ) (hd₀:0< d₀)
    (w₀ : FixedFrameMorseParameter E→E) (Φ : ℝ→E×E→ℝ)
    (Dframe : FixedFrameMorseParameter E→ℝ)
    (Ptest : Set (ℝ×ℝ×E×E)) (K : Set (FixedFrameSegment E)) (Rloc : ℝ)
    (hA : ActualNamedAHighRule (n+1) j εA d₀ Cinv Cgeom Ncap pole T S η Lchart Md w₀ Φ Dframe Ptest K Rloc)
    (b:OrthonormalBasis (Fin (n+2)) ℝ E) (o:E) (cube:FrostmanCube (n+2))
    (e:ℝ) (he:0< e) (heA:e≤εA/2) (heB:e<εB) (he1:e≤1)
    (D:E×E→ℝ) (direction:E×E→DirectionSphere E)
    (O Uphys Zphys:Set E) (hO:IsOpen O) (hUphys:IsOpen Uphys) (hZphys:IsCompact Zphys)
    (hZU:Zphys⊆Uphys) (hcZ:Convex ℝ Zphys)
    (hunit:∀ w:E,‖w‖=1→w∈O) (hΦsmooth:ContDiffOn ℝ ∞ (Φ e) (O×ˢUphys))
    (sep Ldir:ℝ) (hsep:0< sep) (hLdir:0≤ Ldir)
    (Cdir:Set (FixedFrameMorseParameter E))
    (hD:Measurable D) (hw:Measurable direction) (hPhaseM:Measurable (Φ e))
    (hparams:∀ x∈Zphys,∀ y∈Zphys,x≠y→smoothPatchPhysicalMorseParameter e (x,y)∈Cdir)
    (hLipdir:∀ p∈Cdir,∀ p'∈Cdir,dist (w₀ p) (w₀ p')≤ Ldir*dist p p')
    (hmax:∀ x∈Zphys,∀ y∈Zphys,∀ w:E,‖w‖=1→Φ e (w,y)-Φ e (w,x)≤ D (x,y))
    (htouch:∀ x∈Zphys,∀ y∈Zphys,x≠y→let w:=w₀ (smoothPatchPhysicalMorseParameter e (x,y));‖w‖=1∧Φ e (w,y)-Φ e (w,x)=D (x,y))
    (hrootZ:suffixPhysicalCube b o cube⊆Zphys)
    (hdir:∀ x∈Zphys,∀ y∈Zphys,x≠y→(direction (x,y):E)=w₀ (smoothPatchPhysicalMorseParameter e (x,y))) :
    ∃ Kdir≥(0:ℝ),∃ Kdist>0,∃ Kloc>0,∃ KF≥(0:ℝ),∃ CF≥(0:ℝ),
    ∃ CM≥(1:ℝ),∃ CA≥(1:ℝ),∃ CW≥(0:ℝ),∃ Cstar≥(0:ℝ),
    ∀ (Cmask Camp Cword c σ₀:ℝ),CM≤ Cmask→CA≤ Camp→CW≤ Cword→∀ (hc:0 < c),c≤1/2→0<σ₀→
    ∃ N₀:ℕ,∀ {N:ℕ},N≥ N₀→0< N→
    ∀ (ρ:Measure E) [IsFiniteMeasure ρ] (mProfile:ℕ→ℝ)
    (q s:ℕ) (hq:0< q) (hs:0< s) (hsq:s≤ q) (hs₀:σ₀*(N:ℝ)≤ s)
    (PT:FullAnchorTests (SuffixAnchorIndex (n+2)) E) (prof:ℕ→ℕ→ℝ)
    (poleD:DirectionSphere E) (Ctest Jtest:ℝ) (hJtest:0< Jtest)
    (hodd:∀ j (w:DirectionSphere E),suffixProjectionCovector (Φ e) b o cube j (-w)= -suffixProjectionCovector (Φ e) b o cube j w)
    (hgap:∀ i j (w v:DirectionSphere E),dist w v<4*suffixProjectionRadius ((2:ℝ)^N) ((s:ℝ)/N) c j→
      ∀ xy∈suffixProjectionDomain b o cube j,
      ‖suffixProjectionCovector (Φ e) b o cube j v (xy.1-xy.2)-
        suffixProjectionCovector (Φ e) b o cube j w (xy.1-xy.2)‖≤
        suffixProjectionWidth ((2:ℝ)^N) ((s:ℝ)/N) Jtest i j-suffixProjectionWidth ((2:ℝ)^N) ((s:ℝ)/N) Jtest (i+1) j),
    let R := (2:ℝ)^N
    let σ := (s:ℝ)/N
    let Z := (2:ℝ)^s
    let A := actualDyadicCenteredProfile N (n+2) mProfile
    let F := suffixMixedTests PT (suffixOriginalProjectionTests (Φ e) b o cube ρ R σ Jtest c hc prof hodd hgap)
    let ctx : ActualLiteralNamedContext E (n+2) N := ⟨b,o,cube,ρ,A,q,s,F,poleD,D,Φ e,direction,Ctest,actualDyadicModelMass N mProfile⟩
    let Bdiam := Real.sqrt ((n+2:ℕ):ℝ)*cube.side
    let Class := literalCanonicalClassSupport (N:=N) b o cube
    ∀ (hPT:∀ j,PT.radius j=suffixProjectionRadius R σ c j)
      (hProf:∀ p t:ℕ,p≤ t→t≤ N→0≤ prof p t ∧ prof p t≤ R^(profileIntervalCost A p p t+506*σ))
      (hGoodM:∀ i j,MeasurableSet (ctx.tests.good i j))
      (leaves:Finset (FrostmanCube.GridLeaf (n+2) N))
      (hsuppLaw : ∀ᵐ x ∂ρ,x∈Class leaves)
      (hXS : ∀ x∈Class leaves,literalPhysicalNormalize e he.ne' x∈closedBall (0:E) (1/10))
      (hPoints : ∀ p≤ N,∀ j:bCanonicalOccupiedPrefixes leaves p,
        e⁻¹ • suffixPhysicalCentre b o (cube.descend j.val)∈closedBall (0:E) (1/10))
      (hdom : ∀ w∈sphere (0:E) 1,∀ x∈closedBall (0:E) (1/10),(e,(w,x))∈U)
      (hPhase : ∀ w:DirectionSphere E,∀ x∈Class leaves,Φ e (w,x)=e*Ψ (e,(w,literalPhysicalNormalize e he.ne' x)))
      (err : ℝ) (herr:0≤ err) (herrσ:err≤σ)
      (hLower : ∀ j≤ N,∀ u:bCanonicalOccupiedPrefixes leaves j,ENNReal.ofReal (R^(-mProfile j-err))≤ρ (SuffixParent b o cube u.val))
      (hUpper : ∀ j≤ N,∀ P:List (Fin (n+2)→Bool),P.length=j→ρ (SuffixParent b o cube P)≤ ENNReal.ofReal (R^(-mProfile j+err)))
      (hLip:∀ a t:ℕ,a≤ t→|A t-A a|≤((n+2:ℕ):ℝ)/N*((t:ℝ)-a))
      (lossThreshold:ℕ)
      (hGood : ∀ i p g (hp:p≤ N) (hg:g≤ p) (j:bCanonicalOccupiedPrefixes leaves p),
      ctx.tests.good (i+1) ((p,p-g,false),j.val) ⊆
        retainedPhysicalParallelGood Finset.univ Ψ e
          (fun k:bCanonicalOccupiedPrefixes leaves p=>e⁻¹ • suffixPhysicalCentre b o (cube.descend k.val))
          j (Bdiam/(2:ℝ)^g) (directionTestWidth R σ Jtest (i+1:ℕ) p)
          (actualParallelThreshold R σ lossThreshold (fun g p=>profileIntervalCost A p g p) g p:ℝ≥0∞))
      (aperture Aw TlossB TB TA Ttarget Tpay:ℝ)
      (hap:0< aperture) (hap₁:aperture≤1) (hAw:1≤ Aw) (hcapAw:Ccap≤ Aw) (hdiamAw:3*Bdiam≤ Aw)
      (hpayCount:(((N+1)*((N+1)*2):ℕ):ℝ)*Cmask≤ c*Z)
      (hsmall:4*c*(MB*Bdiam)*Jtest≤ Z^450) (hpayGeom:16*MB*Bdiam*((n+1:ℕ)+1)≤ Z^20)
      (hpayWidth:2+MB*Bdiam≤ Z^470) (hpayTol:(16/cube.side+3)^(n+2)≤ Z)
      (hpayCap:CB*(16/aperture+17)^(2*(n+2))≤ R)
      (hpayWord:((2:ℝ)^mOrder*(2:ℝ)^mOrder)^2*(Cword*Cword)^2≤ Z)
      (hpayIBP:((4*Aw*(aperture⁻¹+5))^J)≤ Z)
      (hpayT:((3*(n+2)+1:ℕ):ℝ)+TlossB≤(26*σ)*(J:ℝ)) (hpayResidual:TB+4*err+σ≤ TlossB)
      (hTA:Ttarget+2*σ≤ TA) (hTB:Ttarget+2*σ≤ TB) (hTarget:Tpay+σ≤ Ttarget)
      (hpayA:8*Aw^2*(5+2*aperture⁻¹^2)≤ d₀*Z^2) (hdPay:d₀≤2*R)
      (hOrder:2*(n+3:ℕ)+2+4*err+TA≤32*σ*(j+1:ℕ))
      (hLead:2*(actualHighALeadingCharge (n+1) (Fintype.card (ShellWordTag S (j+1)))
        (separationMeasure (V:=ShellPairSpace E) univ) (ENNReal.ofReal Cgeom)
        (shellGnomonicEnergyCost (Module.finrank ℝ E) Md) (ENNReal.ofReal (Camp*Camp))).toReal≤ Z)
      (hRes:2*((Cinv*d₀^(-((n+1:ℕ):ℝ)/2))*((2:ℝ)^(4*(j+1)+(n+2))))^2≤ Z)
      (base:ℕ) (dmin dmax γ Bmax Cmetric common expensive ηloss:ℝ)
      (hdmin:0< dmin) (hdmax:0< dmax) (hγ:0<γ) (hSep:2*Rloc+γ≤ sep)
      (hRloc:Bdiam≤ Rloc) (hCmetric:0≤ Cmetric) (hBmax:Cmetric*dmax≤ Bmax)
      (hroot:suffixPhysicalCube b o cube⊆closedBall (0:E) (e/160))
      (hPtest:∀ κ∈actualLiteralHighPtest (E:=E) Rloc γ Bmax,∀ hκeq:κ.1=e,∀ hκ₂:0<κ.2.1,
        let F := actualLowPhysicalLeftCoord κ (by rw [hκeq];exact he.ne') hκ₂.ne'
        let G := actualLowPhysicalRightCoord κ (by rw [hκeq];exact he.ne') hκ₂.ne'
        (∀ u∈closedBall (0:E) Rloc,∀ v∈closedBall (0:E) Rloc,
          F u∈closedBall (0:E) (e/80) ∧ G v∈closedBall (0:E) (e/80) ∧ F u≠G v)→κ∈Ptest)
      (hK:retainedCompactSegments (closedBall (0:E) (1/80)) (2*(1/80:ℝ))⊆K)
      (hdepth:∀ a≥ base,((2:ℝ)^a)⁻¹≤ e ∧ ((2:ℝ)^a)⁻¹*Rloc≤ e/160)
      (hDist:∀ x∈suffixPhysicalCube b o cube,∀ y∈suffixPhysicalCube b o cube,dist y x≤ Cmetric*D (x,y))
      (hFrame:∀ x∈suffixPhysicalCube b o cube,∀ y∈suffixPhysicalCube b o cube,x≠y→
        Dframe (smoothPatchPhysicalMorseParameter e (x,y))=D (x,y)∧w₀ (smoothPatchPhysicalMorseParameter e (x,y))=(direction (x,y):E))
      (hDf:Measurable Dframe) (hw₀:Measurable w₀)
      (hCut:2*Real.pi≤ Ctest) (hCutStop:dmax-dmin≤ Ctest) (hCf:1≤ Ctest)
      (hlevelBudget:((2*N+2:ℕ):ℝ)≤ Jtest)
      (hcommon:0≤ common) (hexpensive:0≤ expensive) (hbranch:2≤ R^(common/2))
      (hExp:4*err+σ*((32*(n+2)+lossThreshold+5:ℕ):ℝ)+common/2≤ common+expensive)
      (hDirect:4*err+σ*((32*(n+2)+lossThreshold+3:ℕ):ℝ)≤ common+expensive)
      (hCostN:4*err+σ+common/2≤ common+expensive)
      (hCostF:4*err+2*σ+common/2≤ common+expensive)
      (hSuffix:507*σ≤ common+expensive)
      (hLowCoef:∀ a v:ℕ,v≤ N→
        (2*Ctest/((2/Real.pi)^2*(dmax^(-((n+1:ℕ):ℝ)/2))^2))*
          ((dmin^(-((n+1:ℕ):ℝ)/2))^2*(1+Cstar*((v-a:ℕ):ℝ)))≤ R^(common/2))
      (hHighCoef:∀ v t:ℕ,t≤ N→(2*Ctest/((2/Real.pi)^2*(dmax^(-((n+1:ℕ):ℝ)/2))^2))*((t-v:ℕ):ℝ)≤ R^σ)
      (hDirSmall:∀ a p:ℕ,a+q≤ p→Kdir*(2:ℝ)^(((a:ℝ)-p)/2)<4*c)
      (rSuffix:ℕ) (hrs:1≤ rSuffix) (hrs':Kdist+1≤(rSuffix:ℝ)-1) (hCt:2*(rSuffix:ℝ)≤ Ctest)
      (hSuffixCoef:(((2*⌈Ctest⌉+3).toNat:ℕ):ℝ)*((2*rSuffix+1:ℕ):ℝ)*Kloc≤ R^σ)
      (Bc Ustat Tstat:ℝ) (hcN:(2:ℝ)^(-(s:ℝ))≤ c) (hBc:0≤ Bc) (hT:0≤ Tstat) (hUstat:4*max 1 Ustat≤(2:ℝ)^(19*s))
      (k Kdeg:ℕ) (hKdeg:2/cube.side+2*((n+2:ℕ):ℝ)≤ Kdeg) (hdiam:Bdiam≤1) (hk:1≤((k:ℝ)-2*((n+2:ℕ):ℝ))*cube.side)
      (hpoly:KF*(Bc*Bc)*c^(-((n+1:ℕ):ℝ))*(((2*Kdeg+1)^(2*(n+2)):ℕ):ℝ)≤ R^σ)
      (hcount:(N:ℝ)+1≤ R^σ)
      (hError:∀ W≥(1:ℝ),2*W≤ R→
        let α := (volume:Measure E).toSphere
        let Err := Tstat*(2*W)^((n+1)+3)*((2:ℝ)^(-(s:ℝ)))^(Jstat+1)
        let Ebad := CF*Bc*(2:ℝ)^(-((s:ℝ)*Jrad))*(α univ).toReal+(15/4)*Err*(α univ).toReal
        let Cerr := (15/4)*(Err*α.real univ+(α.real univ+Err)*Err)+Ebad
        Cerr*R^(((n+2:ℕ):ℝ)+4*err)≤ R^(-Tpay))
      (B:Set E) (δ r:ℝ)
      (hδ:0<δ) (heδ:e∈Ioo (-δ) δ) (hB:IsOpen B) (hcB:Convex ℝ B)
      (hr:closedBall (0:E) r⊆B)
      (hΨfull:ContDiffOn ℝ ∞ Ψ (Ioo (-δ) δ ×ˢ (O×ˢB)))
      (hflat:∀ w∈O,∀ x∈B,Ψ (0,(w,x))=⟪x,radialNormalize w⟫_ℝ)
      (hClass:∀ x∈Class leaves,literalPhysicalNormalize e he.ne' x∈closedBall (0:E) r)
      (hdiag:∀ x∈Class leaves,D (x,x)=0)
      (Cstat:Set (FixedFrameMorseParameter E))
      (hCstat:({e}×ˢ retainedCompactSegments (closedBall (0:E) r) (2*r))⊆Cstat)
      (Dstat:FixedFrameMorseParameter E→ℝ)
      (hDstat:∀ x∈Class leaves,∀ y∈Class leaves,x≠y→D (x,y)=Dstat (smoothPatchPhysicalMorseParameter e (y,x)))
      (hcrit:∀ x∈Class leaves,∀ y∈Class leaves,x≠y→∀ w:E,‖w‖=1→
        let p := smoothPatchPhysicalMorseParameter e (y,x)
        zoomAngularGradient Ψ p.1 ((w,p.2.1),p.2.2)=0→w=(direction (x,y):E)∨w=-(direction (x,y):E))
      (cpos cneg : Fin Kstat→FixedFrameMorseParameter E→(E→ℂ)→ℕ→ℂ)
      (hsupport:∀ k p',p'∈Cstat→∀ A l,∃ w:E,‖w‖=1∧
        zoomAngularGradient Ψ p'.1 ((w,p'.2.1),p'.2.2)=0∧
        (cpos k p' A l≠0→w∈tsupport A)∧(cneg k p' A l≠0→ -w∈tsupport A))
      (hcoef:∀ W≥(1:ℝ),∀ p'∈Cstat,∀ A:E→ℂ,ContDiff ℝ ∞ A→
        (∀ w:E,‖w‖=1→∀ k≤ Jstat+Jstat,‖iteratedFDeriv ℝ k A w‖≤(2*W)^k)→
        ∀ l k,k≤ Jstat→‖cpos l p' A k‖≤ Bc*(2*W)^(k+k)∧‖cneg l p' A k‖≤ Bc*(2*W)^(k+k))
      (hStatPoly:∀ W≥(1:ℝ),∀ p'∈Cstat,0< p'.1→0< p'.2.2.1→∀ A:E→ℂ,ContDiff ℝ ∞ A→∀ Vfreq q':ℝ,
        0< Vfreq→4*max 1 Ustat≤ Vfreq*Dstat p'→0≤ q'→4*(2*W)^2/(Vfreq*Dstat p')≤ q'→
        (∀ w:E,‖w‖=1→∀ k≤2*(Jstat+1)+(n+1)+3,‖iteratedFDeriv ℝ k A w‖≤(2*W)^k)→
        ∀ t∈Icc (1/4:ℝ) 4,
        ‖(∫ w : DirectionSphere E,realPhaseExp (Vfreq*t*(p'.1*p'.2.2.1)) (zoomInversePhase Ψ p' w)*A w
            ∂(volume:Measure E).toSphere)-
         ∑ l:FarStationaryIndex Kstat Jstat,farStationaryTerm (n+1) (farStationaryOrder l) Vfreq (Dstat p')
           (farStationarySign l) t (farStationaryCoeff (fun l k=>cpos l p' A k) (fun l k=>cneg l p' A k) l)‖≤ Tstat*(2*W)^((n+1)+3)*q'^(Jstat+1))
      (hmetric:∀ x∈Class leaves,∀ y∈Class leaves,4*c*dist x y≤ D (x,y))
      (hphasegap:∀ x∈Class leaves,∀ y∈Class leaves,∀ w:DirectionSphere E,|Φ e (w,x)-Φ e (w,y)|≤ D (x,y))
      (m M:ℝ) (hm : 0 < m) (hM : 0 < M)
      (hDiamSmall:2*Bdiam≤ c/(2*M))
      (hMetricRoot:∀ x∈Zphys,∀ y∈Zphys,m*dist x y≤ D (x,y)∧D (x,y)≤ M*dist x y)
      (hSepFar:sep≤ c/(2*M)) (hMin:dmin≤ m*c/(2*M)) (hMax:M*(2+2*Bdiam)≤ dmax)
      (hRawPoly:(((2*k+1:ℕ)^(2*(n+2)):ℕ):ℝ)≤ R^σ)
      (hLiftPoly:((((2*k+1:ℕ)^(2*(n+2)):ℕ):ℝ)*((2:ℝ)^mOrder*(2:ℝ)^mOrder)^2*(Cword*Cword)^2≤ R^σ))
      (hηloss:0≤ηloss) (hTpay:ηloss≤ Tpay) (hSphereConst:4*((volume:Measure E).toSphere.real univ)^2≤ R^ηloss)
      (hKpath:(((4*(N/q)+5)+N/s:ℕ):ℝ)≤ R^ηloss) (htwo:2≤ R^ηloss),
      let good := ActualLiteralGlobalGood ctx base sep dmin dmax Cmask Camp c mOrder Ncap η Lchart pole T
      ∀ (x:ActualLiteralAdmissible E (EuclideanSpace ℝ (Fin (n+1))) (n+2) good),
      ctx.fullEnergy x.val≤ R^(2*A x.val.frame.start-
        actualFramePotential A (((n+2:ℕ):ℝ)/N) q x.val.frame+
        (((4*(N/q)+5)+N/s:ℕ):ℝ)*common+((4*(N/q)+5:ℕ):ℝ)*expensive+
        (((n+2:ℕ):ℝ)/N)*(10*q)+(ηloss+((n+2:ℕ):ℝ)*(100*q)/N+4*σ)+ηloss) := by
  classical
  obtain ⟨Kdir,hKd,Kdist,hKdist,Kloc,hKloc,HS⟩ :=
    actualLiteral_suffix_global_witness (E:=E) (V:=EuclideanSpace ℝ (Fin (n+1))) b o cube (Φ e) D direction
      O Uphys Zphys hO hUphys hZphys hZU hcZ hunit hΦsmooth e sep Ldir he hsep hLdir Cdir w₀ hD hparams hLipdir hmax htouch hrootZ hdir
  obtain ⟨CMH,hCMH,CAH,hCAH,CWH,hCWH,Cstar,hCs,HH⟩ :=
    actualLiteral_global_high_low_uniformN_envelope (E:=E) n j J mOrder hU hΨ εA MB εB CB Ccap hMB hCB hCcap HB
      Ncap η hη hηc Lchart pole T hpole ho hLchart hηsupp S hWords d₀ Cinv Cgeom Md hd₀ w₀ Φ Dframe Ptest K Rloc hA 0 0 0
  obtain ⟨CMR,hCMR,HR⟩ := actualLiteral_raw_direct_global_witness (E:=E) n J hU hΨ εA MB εB CB Ccap hMB hCB hCcap HB
  obtain ⟨CML,hCML,CAL,hCAL,CWL,hCWL,HL⟩ := actualLiteral_lifted_direct_global_witness (E:=E) (V:=EuclideanSpace ℝ (Fin (n+1))) n J mOrder
    hU hΨ εA MB εB CB Ccap hMB hCB hCcap HB Ncap η hη hηc Lchart pole T hpole ho hLchart hηsupp
  haveI : Fact (Module.finrank ℝ E=(n+1)+1) := ⟨by simpa [Nat.add_assoc] using (Fact.out : Module.finrank ℝ E=n+2)⟩
  obtain ⟨KF,hKF,CF,hCF,CMF,hCMF,CAF,hCAF,CWF,hCWF,HF⟩ :=
    actualLiteral_global_near_far_uniformN (E:=E) (V:=EuclideanSpace ℝ (Fin (n+1))) (d:=n+2)
      (n+1) (n+1) Jstat Jrad Kstat mOrder Ncap η hη hηc Lchart pole T hpole ho hLchart hηsupp
  obtain ⟨CMS,hCMS,CAS,hCAS,Hsphere⟩ := actualLiteral_global_good_sphere_large_uniform
    (E:=E) (V:=EuclideanSpace ℝ (Fin (n+1))) (d:=n+2) (n+1) J mOrder Ncap η hη hηc Lchart pole T hpole ho hηsupp
  let CM := max CMH (max CMR (max CML (max CMF CMS)))
  let CA := max CAH (max CAL (max CAF CAS))
  let CW := max CWH (max CWL CWF)
  have hCMH' : CMH≤ CM := le_max_left _ _
  have hCMR' : CMR≤ CM := (le_max_left _ _).trans (le_max_right _ _)
  have hCML' : CML≤ CM := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hCMF' : CMF≤ CM := (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
  have hCMS' : CMS≤ CM := (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
  have hCAH' : CAH≤ CA := le_max_left _ _
  have hCAL' : CAL≤ CA := (le_max_left _ _).trans (le_max_right _ _)
  have hCAF' : CAF≤ CA := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hCAS' : CAS≤ CA := (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hCWH' : CWH≤ CW := le_max_left _ _
  have hCWL' : CWL≤ CW := (le_max_left _ _).trans (le_max_right _ _)
  have hCWF' : CWF≤ CW := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨Kdir,hKd,Kdist,hKdist,Kloc,hKloc,KF,hKF,CF,hCF,CM,hCMS.trans hCMS',CA,hCAS.trans hCAS',CW,hCWF.trans hCWF',Cstar,hCs,?_⟩
  intro Cmask Camp Cword c σ₀ hCM hCA hCW hc hc₁ hσ₀
  obtain ⟨N₀,HFar⟩ := HF Cmask Camp c σ₀ (hCMF'.trans hCM) (hCAF'.trans hCA) hc hc₁ hσ₀
  refine ⟨N₀,?_⟩
  intro N hN₀ hN ρ inst mProfile q s hq hs hsq hs₀ PT prof poleD Ctest Jtest hJtest hodd hgap
  dsimp only
  intro hPT hProf hGoodM leaves hsuppLaw hXS hPoints hdom hPhase err herr herrσ hLower hUpper hLip lossThreshold hGood
    aperture Aw TlossB TB TA Ttarget Tpay hap hap₁ hAw hcapAw hdiamAw hpayCount hsmall hpayGeom hpayWidth hpayTol hpayCap hpayWord hpayIBP hpayT hpayResidual hTA hTB hTarget hpayA hdPay hOrder hLead hRes
    base dmin dmax γ Bmax Cmetric common expensive ηloss hdmin hdmax hγ hSep hRloc hCmetric hBmax hroot hPtest hK hdepth hDist hFrame hDf hw₀ hCut hCutStop hCf hlevelBudget
    hcommon hexpensive hbranch hExp hDirect hCostN hCostF hSuffix hLowCoef hHighCoef hDirSmall rSuffix hrs hrs' hCt hSuffixCoef
    Bc Ustat Tstat hcN hBc hT hUstat k Kdeg hKdeg hdiam hk hpoly hcount hError B δ r hδ heδ hB hcB hr hΨfull hflat hClass hdiag Cstat hCstat Dstat hDstat hcrit cpos cneg hsupport hcoef hStatPoly hmetric hphasegap m M hm hM hDiamSmall hMetricRoot hSepFar hMin hMax hRawPoly hLiftPoly hηloss hTpay hSphereConst hKpath htwo x
  let R := (2:ℝ)^N
  let σ := (s:ℝ)/N
  let A := actualDyadicCenteredProfile N (n+2) mProfile
  let F := suffixMixedTests PT (suffixOriginalProjectionTests (Φ e) b o cube ρ R σ Jtest c hc prof hodd hgap)
  let ctx : ActualLiteralNamedContext E (n+2) N := ⟨b,o,cube,ρ,A,q,s,F,poleD,D,Φ e,direction,Ctest,actualDyadicModelMass N mProfile⟩
  let good := ActualLiteralGlobalGood ctx base sep dmin dmax Cmask Camp c mOrder Ncap η Lchart pole T
  have hR:1≤ R := one_le_pow₀ (by norm_num)
  have hRp:0< R := zero_lt_one.trans_le hR
  have hσ:0≤σ := by dsimp [σ]; positivity
  have hModel : ctx.mass=actualDyadicModelMass N mProfile := rfl
  have hProfile : ctx.profile=actualDyadicCenteredProfile N (n+2) mProfile := rfl
  have hRadius : ∀ j,ctx.tests.radius j=suffixProjectionRadius R σ c j :=
    suffixMixed_radius_actual PT _ R σ c hPT (fun _=>rfl)
  have hSphere : ∀ x,good x→x.sphereBound ctx :=
    Hsphere ctx c hc hc₁ hRadius Cmask Camp (hCMS'.trans hCM) (hCAS'.trans hCA) base sep dmin dmax
  have hFinish : ∀ x,good x→x.frame.finish≤ N := fun _ hg=>hg.1.2.1
  have hCountR : (((N+1)*((N+1)*2):ℕ):ℝ)*CMR≤ c*(2:ℝ)^s :=
    (mul_le_mul_of_nonneg_left (hCMR'.trans hCM) (by positivity)).trans hpayCount
  have hCountL : (((N+1)*((N+1)*2):ℕ):ℝ)*CML≤ c*(2:ℝ)^s :=
    (mul_le_mul_of_nonneg_left (hCML'.trans hCM) (by positivity)).trans hpayCount
  have hCword0 : 0≤ Cword := hCWF.trans (hCWF'.trans hCW)
  have hWordL : ((2:ℝ)^mOrder*(2:ℝ)^mOrder)^2*(CWL*CWL)^2≤(2:ℝ)^s := by
    refine le_trans ?_ hpayWord
    have hh:=hCWL'.trans hCW
    gcongr <;> positivity
  have hWordF : ((((2*k+1:ℕ)^(2*(n+2)):ℕ):ℝ)*((2:ℝ)^mOrder*(2:ℝ)^mOrder)^2*(CWF*CWF)^2≤ R^σ) := by
    refine le_trans ?_ hLiftPoly
    have hh:=hCWF'.trans hCW
    gcongr <;> positivity
  have hTDirect : Tpay+4*err+σ≤ TlossB := by linarith only [hpayResidual,hTB,hTarget,hσ]
  have hDirectRaw : 4*err+σ*((32*(n+2)+lossThreshold+2:ℕ):ℝ)≤ common+expensive := by
    push_cast at hDirect ⊢
    nlinarith only [hDirect,hσ]
  have hLevel (y:ActualLiteralFullState E (EuclideanSpace ℝ (Fin (n+1))) (n+2)) (hg:good y) :
      ((y.frame.level+2:ℕ):ℝ)≤ Jtest := by
    have hh:=ActualDescentFrame.historyGood_level hg.1
    exact (by exact_mod_cast (show y.frame.level+2≤2*N+2 by omega) : ((y.frame.level+2:ℕ):ℝ)≤((2*N+2:ℕ):ℝ)).trans hlevelBudget
  have hFarDim : ((n+1:ℕ):ℝ)=((n+2:ℕ):ℝ)-1 := by push_cast; ring
  have hDiamSmall' : 2*Real.sqrt ((n+2:ℕ):ℝ)*ctx.cube.side≤ c/(2*M) := by simpa only [mul_assoc] using hDiamSmall
  have hMax' : M*(2+2*Real.sqrt ((n+2:ℕ):ℝ)*ctx.cube.side)≤ dmax := by simpa only [mul_assoc] using hMax
  have hLossF' : 0≤ (2*err+2*err+σ)+σ := by positivity
  have hNearCost' : 2*err+2*err+σ+common/2≤ common+expensive := by linarith only [hCostN]
  have hFarCost' : (2*err+2*err+σ)+σ+common/2≤ common+expensive := by linarith only [hCostF]
  have localRule : ∀ x:ActualLiteralAdmissible E (EuclideanSpace ℝ (Fin (n+1))) (n+2) good,
      x.val.frame.start+100*ctx.q< x.val.frame.finish→
        Nonempty (ActualLiteralLocalWitness ctx good R (R^(-Tpay)) common expensive x) := by
    apply actualLiteral_global_local_from_six_rules ctx base sep dmin dmax Cmask Camp c mOrder Ncap η Lchart pole T hq hsq R (R^(-Tpay)) common expensive
    · intro a t i P Q hv hg hwidth ht p hp hbranch'
      have hmargin:=selecting_inner_margins hq hp.1
      have hi : (i:ℝ)≤ Jtest := (by exact_mod_cast (show i≤ i+2 by omega) : (i:ℝ)≤((i+2:ℕ):ℝ)).trans (hLevel _ hg)
      have hProf' := hProf p t (by omega) ht
      have hPay : (((2*⌈Ctest⌉+3).toNat:ℕ):ℝ)*((2*rSuffix+1:ℕ):ℝ)*Kloc*prof p t≤ R^(profileIntervalCost A p p t+507*σ) := by
        calc
          _ ≤ R^σ*prof p t := mul_le_mul_of_nonneg_right hSuffixCoef hProf'.1
          _ ≤ R^σ*R^(profileIntervalCost A p p t+506*σ) := mul_le_mul_of_nonneg_left hProf'.2 (by positivity)
          _ = _ := by rw [←Real.rpow_add hRp];congr 1;ring
      exact HS ρ A q s hq R σ c Jtest hR hσ hc hJtest PT hPT prof hodd hgap poleD Ctest (actualDyadicModelMass N mProfile)
        a p t i ht hwidth hp hbranch' hi P Q hv.1 hv.2.1 hg.2.2.2.2.1
        hProf'.1 (hDirSmall a p (by omega)) rSuffix hrs hrs' hCt
        (by unfold actualDyadicModelMass;positivity) base dmin dmax Cmask Camp c mOrder Ncap η Lchart pole T hg
        (R^(-Tpay)) common expensive (507*σ) (by positivity) (by positivity) hSuffix hPay
    · intro a t i P Q hv hg hwidth ht p hp hhalf
      exact HH Cmask Camp Cword (hCMH'.trans hCM) (hCAH'.trans hCA) (hCWH'.trans hCW)
        ctx hN hq hs hsq mProfile (fun _=>rfl) (fun _=>rfl) e he heA heB leaves hsuppLaw hXS hPoints hdom hPhaseM hPhase rfl
        lossThreshold err c aperture Aw Jtest TlossB TB TA Ttarget herr hc hc₁ hap hap₁ hAw hcapAw hdiamAw hJtest hpayCount
        hsmall hpayGeom hpayWidth hpayTol hpayCap hpayWord hpayIBP hpayT hpayResidual hTA hTB hpayA hdPay hOrder hLead hRes
        hRadius hGood hLower hUpper base sep dmin dmax γ Bmax Cmetric common expensive Tpay hdmin hdmax hγ hSep hRloc he1 hCmetric hBmax
        hroot hPtest hK hdepth hDist hD hw hFrame hDf hw₀ hGoodM hCut hCutStop hlevelBudget hcommon hbranch hExp hTarget
        hLowCoef hHighCoef a t p i P Q hv.1 hv.2.1 ht hwidth hp hhalf hg
    · intro a₀ t₀ a v i P Q m₁ m₂ hv hg hwidth hvtN ha₀ hvt hslack hsplit D hD' hDa hDv hDL
      exact HR ctx hN hq hs hsq mProfile (fun _=>rfl) (fun _=>rfl) e he heA heB leaves hsuppLaw hXS hPoints hdom hPhaseM hPhase
        lossThreshold err c aperture Aw Jtest TlossB Tpay herr hc hc₁ hap hap₁ hAw hcapAw hdiamAw hJtest hCountR
        hsmall hpayGeom hpayWidth hpayTol hpayCap hpayIBP hpayT hTDirect hRadius hGood hLower hUpper
        a₀ t₀ a v i P Q hv.1 hv.2.1 hwidth hvtN ha₀ hvt hslack hsplit D hD' hDa hDv hDL (hLevel _ hg)
        base sep dmin dmax Cmask Camp mOrder Ncap η Lchart pole T m₁ m₂ hg common expensive hDirectRaw
    · intro a₀ t₀ a v i P Q u w hv hg hwidth hvtN ha₀ hvt hslack hsplit D hD' hDa hDv hDL
      exact HL ctx hN hq hs hsq mProfile (fun _=>rfl) (fun _=>rfl) e he heA heB leaves hsuppLaw hXS hPoints hdom hPhaseM hPhase
        lossThreshold err c aperture Aw Jtest TlossB Tpay herr hc hc₁ hap hap₁ hAw hcapAw hdiamAw hJtest hCountL
        hsmall hpayGeom hpayWidth hpayTol hpayCap hWordL hpayIBP hpayT hTDirect hRadius hGood hLower hUpper
        a₀ t₀ a v i P Q hv.1 hv.2.1 hwidth hvtN ha₀ hvt hslack hsplit D hD' hDa hDv hDL (hLevel _ hg)
        base sep dmin dmax Cmask Camp (hCML'.trans hCM) (hCAL'.trans hCA) u w hg common expensive hDirect
    · intro a₀ t₀ a v i P Q m₁ m₂ hv hg hwidth hvtN ha₀ hvt hslack hsplit
      exact (HFar hN₀ hN ctx hFarDim mProfile rfl rfl base a₀ t₀ a v i P Q hv.1 hv.2.1 hwidth hvtN ha₀ hvt hslack hsplit
        hq hs hs₀ hCf hD hPhaseM leaves hsuppLaw err herr hLower hUpper hRadius Bc Ustat Tstat hcN hBc hT hUstat k Kdeg hKdeg hdiam hk
        σ σ Tpay common expensive (common/2) hpoly hcount hU hΨ e he O B δ r hError hXS hdom hPhase hδ heδ hO hB hcB hunit hr hΨfull hflat hClass hdiag Cstat hCstat Dstat hDstat hcrit
        cpos cneg hsupport hcoef hStatPoly (fun b hb P Q=>actualLiteral_suffix_relation_measurable ctx hw hGoodM b v (i+1) P Q)
        hmetric hphasegap Zphys hrootZ m M sep dmin dmax hm hM hDiamSmall' hMetricRoot hSepFar hMin hMax' hRawPoly hWordF
        hLossF' (by positivity) hbranch hNearCost' hFarCost').1 m₁ m₂ hg
    · intro a₀ t₀ a v i P Q u w hv hg hwidth hvtN ha₀ hvt hslack hsplit
      exact (HFar hN₀ hN ctx hFarDim mProfile rfl rfl base a₀ t₀ a v i P Q hv.1 hv.2.1 hwidth hvtN ha₀ hvt hslack hsplit
        hq hs hs₀ hCf hD hPhaseM leaves hsuppLaw err herr hLower hUpper hRadius Bc Ustat Tstat hcN hBc hT hUstat k Kdeg hKdeg hdiam hk
        σ σ Tpay common expensive (common/2) hpoly hcount hU hΨ e he O B δ r hError hXS hdom hPhase hδ heδ hO hB hcB hunit hr hΨfull hflat hClass hdiag Cstat hCstat Dstat hDstat hcrit
        cpos cneg hsupport hcoef hStatPoly (fun b hb P Q=>actualLiteral_suffix_relation_measurable ctx hw hGoodM b v (i+1) P Q)
        hmetric hphasegap Zphys hrootZ m M sep dmin dmax hm hM hDiamSmall' hMetricRoot hSepFar hMin hMax' hRawPoly hWordF
        hLossF' (by positivity) hbranch hNearCost' hFarCost').2 u w hg
  exact actualLiteral_global_energy_bound_exact ctx mProfile hModel hProfile hN (by omega) hq hs hsq hD hLip good hSphere hFinish
    err σ ηloss common expensive Tpay herr herrσ hηloss hσ hcommon hexpensive hTpay hUpper hSphereConst localRule hKpath htwo x
end
end Falconer
