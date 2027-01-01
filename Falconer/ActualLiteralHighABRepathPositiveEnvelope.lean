import Falconer.ActualLiteralPositiveRepath
import Falconer.ActualLiteralHighABShellUniformNEnvelope
import Falconer.ActualLiteralHighBFamilyUniformN
import Falconer.ActualLiteralPairAdmissible
import Falconer.ActualHighJointANumeric
import Falconer.ActualLiteralHighRawJetsUniformN
import Falconer.ActualHighAffineModelMass
import Falconer.ActualHighAChargeOuter
import Falconer.ActualLiteralNamedHighAPaid
import Falconer.ActualLiteralNamedFullHighTransport
import Falconer.ActualHighWordOrder
import Falconer.ActualLiteralHFinite
import Falconer.ActualLiteralHighBOutputReal
import Falconer.ActualLiteralNamedFullBudget
import Falconer.ActualHighBLiftedMargins
import Falconer.ActualBCanonicalDirectPersistent
import Falconer.ActualBDyadicGeometryPacket
import Falconer.ActualBDegreeProfilePacket
import Falconer.ActualBModelScalePacket
import Falconer.ActualHighDirectDescriptorData
open Set MeasureTheory Metric Filter
open scoped ContDiff ENNReal BigOperators RealInnerProductSpace
namespace Falconer
noncomputable section
set_option maxHeartbeats 2000000
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E] [HasContDiffBump E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E]
  [MeasurableSpace (ShellPairSpace E)] [BorelSpace (ShellPairSpace E)]
  [HasContDiffBump (FixedFrameMorseParameter E)] {N : ℕ}

/-- The concrete literal lifted direct frame: all original class
path, same-phase, model, mask, dyadic geometry and loss inputs
are named. The selected child is a true original path pair and
remaining inherited words, not a separately assigned H. -/
theorem actualLiteral_high_AB_shell_uniformN_positive_envelope (n j J mOrder : ℕ)
    [Fact (Module.finrank ℝ E=n+2)] [IsFiniteMeasure ((volume : Measure E).toSphere)]
    {Ψ : ℝ×(E×E)→ℝ} {U : Set (ℝ×(E×E))} (hU : IsOpen U) (hΨ : ContDiffOn ℝ ∞ Ψ U)
    (εA MB εB CB Ccap : ℝ) (hMB : 0≤MB) (hCB : 0≤CB) (hCcap : 0≤Ccap)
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
    (d₀ Cinv Cgeom Md : ℝ) (hd₀:0<d₀)
    (w₀ : FixedFrameMorseParameter E→E) (Φ : ℝ→E×E→ℝ)
    (Dframe : FixedFrameMorseParameter E→ℝ)
    (Ptest : Set (ℝ×ℝ×E×E)) (K : Set (FixedFrameSegment E)) (Rloc : ℝ)
    (hA : ActualNamedAHighRule (n+1) j εA d₀ Cinv Cgeom Ncap pole T S η Lchart Md w₀ Φ Dframe Ptest K Rloc)
    (CmaskBase CampBase CwordBase : ℝ) :
    ∃ CM≥max 1 CmaskBase,∃ CA≥max 1 CampBase,∃ CW≥max 0 CwordBase,
    ∀ (Cmask Camp Cword:ℝ),CM≤Cmask→CA≤Camp→CW≤Cword→
    ∀ {N : ℕ} (ctx : ActualLiteralNamedContext E (n+2) N) [IsFiniteMeasure ctx.measure]
    (hN : 0<N) (hq : 0<ctx.q) (hs : 0<ctx.s) (hsq : ctx.s≤ctx.q)
    (mProfile : ℕ→ℝ)
    (hModel : ∀ j,ctx.mass j=actualDyadicModelMass N mProfile j)
    (hProfile : ∀ j,ctx.profile j=actualDyadicCenteredProfile N (n+2) mProfile j)
    (e : ℝ) (he : 0<e) (heA : e≤εA/2) (heB:e<εB)
    (leaves : Finset (FrostmanCube.GridLeaf (n+2) N))
    (hsuppLaw : ∀ᵐ x ∂ctx.measure,x∈literalCanonicalClassSupport ctx.basis ctx.origin ctx.cube leaves)
    (hXS : ∀ x∈literalCanonicalClassSupport ctx.basis ctx.origin ctx.cube leaves,
      literalPhysicalNormalize e he.ne' x∈closedBall (0:E) (1/10))
    (hPoints : ∀ p≤N,∀ j : bCanonicalOccupiedPrefixes leaves p,
      e⁻¹ • suffixPhysicalCentre ctx.basis ctx.origin (ctx.cube.descend j.val)∈closedBall (0:E) (1/10))
    (hdom : ∀ w∈sphere (0:E) 1,∀ x∈closedBall (0:E) (1/10),(e,(w,x))∈U)
    (hPhaseM : Measurable ctx.phase)
    (hPhase : ∀ w : DirectionSphere E,∀ x∈literalCanonicalClassSupport ctx.basis ctx.origin ctx.cube leaves,
      ctx.phase (w,x)=e*Ψ (e,(w,literalPhysicalNormalize e he.ne' x)))
    (hΦeq : ctx.phase=Φ e),
    let R := (2:ℝ)^N
    let σ := (ctx.s:ℝ)/N
    let Z := (2:ℝ)^ctx.s
    let Bdiam := Real.sqrt ((n+2:ℕ):ℝ)*ctx.cube.side
    ∀ (lossThreshold : ℕ) (err c aperture Aw Jtest TlossB TB TA Ttarget : ℝ),
    0≤err → 0<c → c≤1/2 → 0<aperture → aperture≤1 →
    1≤Aw → Ccap≤Aw → 3*Bdiam≤Aw → 0<Jtest →
    (((N+1)*((N+1)*2):ℕ):ℝ)*Cmask≤c*Z →
    4*c*(MB*Bdiam)*Jtest≤Z^450 → 16*MB*Bdiam*((n+1:ℕ)+1)≤Z^20 →
    2+MB*Bdiam≤Z^470 → (16/ctx.cube.side+3)^(n+2)≤Z →
    CB*(16/aperture+17)^(2*(n+2))≤R →
    ((2:ℝ)^mOrder*(2:ℝ)^mOrder)^2*(Cword*Cword)^2≤Z →
    ((4*Aw*(aperture⁻¹+5))^J)≤Z →
    ((3*(n+2)+1:ℕ):ℝ)+TlossB≤(26*σ)*(J:ℝ) → TB+4*err+σ≤TlossB →
    Ttarget+2*σ≤TA → Ttarget+2*σ≤TB →
    8*Aw^2*(5+2*aperture⁻¹^2)≤d₀*Z^2 → d₀≤2*R →
    2*(n+3:ℕ)+2+4*err+TA≤32*σ*(j+1:ℕ) →
    2*(actualHighALeadingCharge (n+1) (Fintype.card (ShellWordTag S (j+1)))
      (separationMeasure (V:=ShellPairSpace E) univ) (ENNReal.ofReal Cgeom)
      (shellGnomonicEnergyCost (Module.finrank ℝ E) Md) (ENNReal.ofReal (Camp*Camp))).toReal≤Z →
    2*((Cinv*d₀^(-((n+1:ℕ):ℝ)/2))*((2:ℝ)^(4*(j+1)+(n+2))))^2≤Z →
    (∀ j,ctx.tests.radius j=suffixProjectionRadius R σ c j) →
    (∀ i p g (hp:p≤N) (hg:g≤p) (j:bCanonicalOccupiedPrefixes leaves p),
      ctx.tests.good (i+1) ((p,p-g,false),j.val) ⊆
        retainedPhysicalParallelGood Finset.univ Ψ e
          (fun k:bCanonicalOccupiedPrefixes leaves p=>e⁻¹ • suffixPhysicalCentre ctx.basis ctx.origin (ctx.cube.descend k.val))
          j (Bdiam/(2:ℝ)^g) (directionTestWidth R σ Jtest (i+1:ℕ) p)
          (actualParallelThreshold R σ lossThreshold (fun g p=>profileIntervalCost ctx.profile p g p) g p:ℝ≥0∞)) →
    (∀ j≤N,∀ u:bCanonicalOccupiedPrefixes leaves j,
      ENNReal.ofReal (R^(-mProfile j-err))≤ctx.measure (SuffixParent ctx.basis ctx.origin ctx.cube u.val)) →
    (∀ j≤N,∀ P : List (Fin (n+2)→Bool),P.length=j→
      ctx.measure (SuffixParent ctx.basis ctx.origin ctx.cube P)≤ENNReal.ofReal (R^(-mProfile j+err))) →
    ∀ (a t p v i : ℕ) (P Q : List (Fin (n+2)→Bool))
      (hlenP : P.length=a) (hlenQ:Q.length=a)
      (htN:t≤N) (hwidth:a+100*ctx.q<t) (hp:IsSelectedRepresentative ctx.profile ctx.q N a t p)
      (hhalf:2*p≤a+t) (hpv:p≤v) (hvt:v≤t) (hnear:t-v<ctx.s)
      (hlevel : ((i+2:ℕ):ℝ)≤Jtest)
      (hPosP : 0<ctx.measure.real (SuffixParent ctx.basis ctx.origin ctx.cube P))
      (hPosQ : 0<ctx.measure.real (SuffixParent ctx.basis ctx.origin ctx.cube Q))
      (κ : ℝ×ℝ×E×E) (hκ : κ∈Ptest) (hκeq : κ.1=e) (hκ₂ : 0<κ.2.1)
      (hscale : (κ.1*κ.2.1)⁻¹=(2:ℝ)^a)
      (hgeom : ∀ u∈closedBall (0:E) Rloc, ∀ v∈closedBall (0:E) Rloc,
        (shellCellFrame κ (u,v)).2∈K),
      let F := actualLowPhysicalLeftCoord κ (by rw [hκeq]; exact he.ne') hκ₂.ne'
      let G := actualLowPhysicalRightCoord κ (by rw [hκeq]; exact he.ne') hκ₂.ne'
      let X := SuffixParent ctx.basis ctx.origin ctx.cube P
      let Y := SuffixParent ctx.basis ctx.origin ctx.cube Q
      let μ₁ := shellModelMeasure (ctx.measure.map F.symm) (F.symm '' X) (ctx.mass a)
      let μ₂ := shellModelMeasure (ctx.measure.map G.symm) (G.symm '' Y) (ctx.mass a)
      let a₁ := fun z : E×E=>(actualLowPhysicalEndpointMask N ctx.basis ctx.origin ctx.cube ctx.profile
        ctx.q a t i ctx.tests ctx.pole (F z.1,z.2):ℂ)
      let a₂ := fun z : E×E=>(actualLowPhysicalEndpointMask N ctx.basis ctx.origin ctx.cube ctx.profile
        ctx.q a t i ctx.tests ctx.pole (G z.1,z.2):ℂ)
      (∀ᵐ x ∂μ₁,x∈closedBall (0:E) Rloc) →
      (∀ᵐ y ∂μ₂,y∈closedBall (0:E) Rloc) →
      ∃ P' Q' : List (Fin (n+2)→Bool),
        ∃ u w : ActualLiteralLiftedEndpoint E (EuclideanSpace ℝ (Fin (n+1))),
        P'.length=p ∧ Q'.length=p ∧ P'.take a=P ∧ Q'.take a=Q ∧
        0<ctx.measure.real (SuffixParent ctx.basis ctx.origin ctx.cube P') ∧
        0<ctx.measure.real (SuffixParent ctx.basis ctx.origin ctx.cube Q') ∧
        ActualLiteralPairAdmissible ctx a t p Cmask Camp c mOrder η Lchart pole T u w ∧
        ENNReal.ofReal (((2:ℝ)^a)⁻¹)*(∫⁻ r in Icc ((2:ℝ)^v/2) (2*(2:ℝ)^v),
          ‖shellPhysicalTargetAggregate μ₁ μ₂ (fun x=>Dframe (shellCellFrame κ x))
            (fun x : E×E=>a₁ (x.1,w₀ (shellCellFrame κ x))*star (a₂ (x.2,w₀ (shellCellFrame κ x))))
            (n+1) ((2:ℝ)^a) r‖ₑ^2) ≤
          ENNReal.ofReal (R^(-2*(ctx.profile p-ctx.profile a)+profileIntervalCost ctx.profile p a p+
              4*err+σ*((32*(n+2)+lossThreshold+4:ℕ):ℝ))*
            ctx.fullEnergy (.lifted a t p v i P' Q' u w)+R^(-Ttarget)) := by
  classical
  obtain ⟨Cmask,hCmask,Camp,hCamp,Cword,hCword,HD⟩ :=
    actualLiteral_high_AB_shell_uniformN_envelope (E:=E) n j J mOrder hU hΨ εA MB εB CB Ccap hMB hCB hCcap HB
      Ncap η hη hηc Lchart pole T hpole ho hLchart hηsupp S hWords d₀ Cinv Cgeom Md hd₀
      w₀ Φ Dframe Ptest K Rloc hA CmaskBase CampBase CwordBase
  refine ⟨Cmask,hCmask,Camp,hCamp,Cword,hCword,?_⟩
  intro GM GA GW hGM hGA hGW
  intro N ctx inst hN hq hs hsq mProfile hModel hProfile e he heA heB leaves hsuppLaw hXS hPoints hdom hPhaseM hPhase hΦeq
  dsimp only
  intro lossThreshold err c aperture Aw Jtest TlossB TB TA Ttarget herr hc hc₁ hap hap₁ hAw hcapAw hdiamAw hJtest hpayCount
    hsmall hpayGeom hpayWidth hpayTol hpayCap hpayWord hpayIBP hpayT hpayResidual hTA hTB hpayA hdPay hOrder hLead hRes
    hRadius hGood hLower hUpper
    a t p v i P Q hlenP hlenQ htN hwidth hp hhalf hpv hvt hnear hlevel hPosP hPosQ κ hκ hκeq hκ₂ hscale hgeom hμ₁ hμ₂
  obtain ⟨P₀,Q₀,u,w,hplen,hqlen,hPpre,hQpre,hPair,hPay⟩ :=
    HD GM GA GW hGM hGA hGW ctx hN hq hs hsq mProfile hModel hProfile e he heA heB leaves hsuppLaw hXS hPoints hdom hPhaseM hPhase hΦeq
      lossThreshold err c aperture Aw Jtest TlossB TB TA Ttarget herr hc hc₁ hap hap₁ hAw hcapAw hdiamAw hJtest hpayCount
      hsmall hpayGeom hpayWidth hpayTol hpayCap hpayWord hpayIBP hpayT hpayResidual hTA hTB hpayA hdPay hOrder hLead hRes
      hRadius hGood hLower hUpper
      a t p v i P Q hlenP hlenQ htN hwidth hp hhalf hpv hvt hnear hlevel hPosP hPosQ κ hκ hκeq hκ₂ hscale hgeom hμ₁ hμ₂
  have hap' : a≤p := by
    have hh := selecting_inner_margins hq hp.1
    omega
  let f := fun (X Y:List (Fin (n+2)→Bool))=>ActualLiteralFullState.lifted a t p v i X Y u w
  obtain ⟨P',Q',hP',hQ',hPpre',hQpre',hPpos,hQpos,hE⟩ :=
    actualLiteral_positive_repath ctx leaves a p hap' (hpv.trans (hvt.trans htN)) P Q P₀ Q₀ hlenP hlenQ hplen hqlen hPpre hQpre
      hsuppLaw hPosP hPosQ (by positivity : 0<((2:ℝ)^N)^(-mProfile p-err)) (hLower p (hpv.trans (hvt.trans htN))) f (fun _ _=>rfl)
  refine ⟨P',Q',u,w,hP',hQ',hPpre',hQpre',hPpos,hQpos,hPair,?_⟩
  exact hPay.trans (ENNReal.ofReal_le_ofReal (add_le_add_right (mul_le_mul_of_nonneg_left hE (by positivity)) _))
end
end Falconer
