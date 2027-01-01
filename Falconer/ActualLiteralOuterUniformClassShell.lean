import Falconer.ActualLiteralOuterHighABPaid
import Falconer.ActualLiteralOuterNumericGeometryPacket
import Falconer.ActualLiteralOuterNonunitNumeric
import Falconer.ActualLiteralOuterEndpointUniform
import Falconer.ActualLiteralOuterMixedAdmissUniform
import Falconer.ActualLiteralOuterRootMass
import Falconer.ActualLiteralOuterRawMaskJets
import Falconer.ActualLiteralOuterDistinctModel
import Falconer.ActualLiteralOuterGlobalStart
import Falconer.ActualLiteralOuterPaidGain
import Falconer.ActualLiteralOuterNonunitPaid
import Falconer.ActualLiteralOuterNormalizedBudgetTest
import Falconer.ActualLiteralOuterBChildEq
import Falconer.ActualLiteralOuterTargetTransport
import Falconer.ActualLiteralOuterNonunitScale
import Falconer.ActualHighACharge
open Set MeasureTheory Metric
open scoped ENNReal ContDiff BigOperators InnerProductSpace
namespace Falconer
noncomputable section
set_option maxHeartbeats 9000000
variable {E:Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E] [HasContDiffBump E]
  [MeasurableSpace (ShellPairSpace E)] [BorelSpace (ShellPairSpace E)]
  [HasContDiffBump (FixedFrameMorseParameter E)] {N:ℕ}
/-- Genuine two-class outer A+B on the actual half-open original
depth-c children. The only named H input is the literal original
mixed lifted child energy, proved from duplicated admissible
starting states. Actual B symbols and tests are transported from
the exact outer lift carrier, not assumed independently. -/
theorem actualLiteralOuter_uniform_class_shell (n j JB mOrder Ncap:ℕ)
    [Fact (Module.finrank ℝ E=n+2)] [IsFiniteMeasure ((volume:Measure E).toSphere)]
    (ε d₀ Cinv Cgeom MB εB CB Ccap:ℝ) (hε:0<ε)
    (pole:Fin Ncap→E) (T:Fin Ncap→EuclideanSpace ℝ (Fin (n+1))→ₗᵢ[ℝ] E)
    (S:Fin Ncap→ℕ→Finset (ZoomInverseWord (EuclideanSpace ℝ (Fin (n+1)))))
    (η:Fin Ncap→E→ℝ) (L:Fin Ncap→(ℝ×EuclideanSpace ℝ (Fin (n+1)))≃L[ℝ] E)
    (hη:∀ k,ContDiff ℝ ∞ (η k)) (hηc:∀ k,HasCompactSupport (η k))
    (hpole:∀ k,‖pole k‖=1) (ho:∀ k z,@inner ℝ E _ (pole k) (T k z)=0)
    (hL:∀ k t z,L k (t,z)=t • pole k+T k z)
    (hsupp:∀ k,tsupport (η k)⊆{q|0<((L k).symm q).1})
    (Md:ℝ) (w₀:FixedFrameMorseParameter E→E) (Φ:ℝ→E×E→ℝ) (Ψ:ℝ×(E×E)→ℝ)
    (D:FixedFrameMorseParameter E→ℝ) (Ptest:Set (ℝ×ℝ×E×E)) (K:Set (FixedFrameSegment E)) (Rloc:ℝ)
    (O:Set E) (hSphere:∀ w:E,‖w‖=1→w∈O)
    (hphys:∀ a∈Ioo 0 ε,Measurable (Φ a) ∧
      ∃ Φraw:E×E→ℝ,EqOn (Φ a) Φraw (O×ˢball (0:E) (9*(a/80))) ∧
        (∀ w x,w∈O→x∈ball (0:E) (9*(a/80))→Φraw (w,x)=a*Ψ (a,(w,a⁻¹ • x))))
    (HA:ActualNamedAHighRule (n+1) j ε d₀ Cinv Cgeom Ncap pole T S η L Md w₀ Φ D Ptest K Rloc)
    (HB:ActualBRuleOnACollar n JB Ψ ε MB εB CB Ccap)
    {U:Set (ℝ×(E×E))} (hU:IsOpen U) (hΨ:ContDiffOn ℝ ∞ Ψ U)
    (hd₀:0<d₀) (hMB:0≤MB) (hCB:0≤CB) (hCcap:0≤Ccap)
    (hWords:∀ tag:ShellWordTag S (j+1),
      (endpointWordSplits tag.2.2.1.1.toList)[tag.2.2.2].1.length ≤ mOrder ∧
      (endpointWordSplits tag.2.2.1.1.toList)[tag.2.2.2].2.length ≤ mOrder)
    (CM₀ CA₀ CW₀:ℝ) :
    ∃ CM≥max 1 CM₀,∃ CA≥max 1 CA₀,∃ CW≥max 0 CW₀,
    ∀ {N:ℕ} (hN:0<N)
    (ctx₁ ctx₂:ActualLiteralNamedContext E (n+2) N) [IsFiniteMeasure ctx₁.measure] [IsFiniteMeasure ctx₂.measure]
    (hbasis:ctx₂.basis=ctx₁.basis) (horigin:ctx₂.origin=ctx₁.origin) (hcube:ctx₂.cube=ctx₁.cube)
    (hq₁:0<ctx₁.q) (hq₂:0<ctx₂.q) (hqSame:ctx₂.q=ctx₁.q) (hs:0<ctx₁.s) (hsSame:ctx₂.s=ctx₁.s)
    (mP₁ mP₂:ℕ→ℝ) (hModel₁:∀ a,ctx₁.mass a=actualDyadicModelMass N mP₁ a)
    (hModel₂:∀ a,ctx₂.mass a=actualDyadicModelMass N mP₂ a)
    (hProfile₁:∀ a,ctx₁.profile a=actualDyadicCenteredProfile N (n+2) mP₁ a)
    (hProfile₂:∀ a,ctx₂.profile a=actualDyadicCenteredProfile N (n+2) mP₂ a)
    (hZero₁:mP₁ 0=0) (hZero₂:mP₂ 0=0)
    (c:ℕ) (hc4:4*c≤N) (h20:20*ctx₁.s≤N)
    (leaves₁ leaves₂:Finset (FrostmanCube.GridLeaf (n+2) N))
    (hAE₁:∀ᵐ x ∂ctx₁.measure,x∈literalCanonicalClassSupport ctx₁.basis ctx₁.origin ctx₁.cube leaves₁)
    (hAE₂:∀ᵐ x ∂ctx₂.measure,x∈literalCanonicalClassSupport ctx₂.basis ctx₂.origin ctx₂.cube leaves₂)
    (p:ℝ×ℝ×E×E) (hp:p∈Ptest) (hp₁:0<p.1) (hpε:p.1≤ε/2) (hpB:p.1<εB) (hp₂:0<p.2.1)
    (hgeom:∀ u∈closedBall (0:E) Rloc,∀ v∈closedBall (0:E) Rloc,(shellCellFrame p (u,v)).2∈K),
    let F := actualLowPhysicalLeftCoord p hp₁.ne' hp₂.ne'
    let G := actualLowPhysicalRightCoord p hp₁.ne' hp₂.ne'
    let K₁ := literalCanonicalClassSupport ctx₁.basis ctx₁.origin ctx₁.cube leaves₁
    let K₂ := literalCanonicalClassSupport ctx₂.basis ctx₂.origin ctx₂.cube leaves₂
    let S₀ := closedBall (0:E) (1/10)
    let Nrm : E → E := literalPhysicalNormalize (E:=E) p.1 hp₁.ne'
    (∀ x∈K₁,F.symm x∈closedBall (0:E) Rloc) →
    (∀ y∈K₂,G.symm y∈closedBall (0:E) Rloc) →
    (∀ x∈K₁,Nrm x∈S₀) → (∀ y∈K₂,Nrm y∈S₀) →
    (∀ v:bCanonicalOccupiedPrefixes leaves₁ c,p.1⁻¹ • suffixPhysicalCentre ctx₁.basis ctx₁.origin (ctx₁.cube.descend v.val)∈S₀) →
    (∀ v:bCanonicalOccupiedPrefixes leaves₂ c,p.1⁻¹ • suffixPhysicalCentre ctx₂.basis ctx₂.origin (ctx₂.cube.descend v.val)∈S₀) →
    (∀ w∈sphere (0:E) 1,∀ x∈S₀,(p.1,(w,x))∈U) →
    (∀ w:DirectionSphere E,∀ x∈K₁,ctx₁.phase (w,x)=p.1*Ψ (p.1,(w,Nrm x))) →
    (∀ w:DirectionSphere E,∀ x∈K₂,ctx₂.phase (w,x)=p.1*Ψ (p.1,(w,Nrm x))) →
    ctx₁.phase=Φ p.1 → ctx₂.phase=Φ p.1 →
    ∀ (m₁ m₂:E→ℂ), Measurable m₁ → Measurable m₂ → (∀ x,‖m₁ x‖≤1) → (∀ x,‖m₂ x‖≤1) →
    ∀ (Dphys:E×E→ℝ) (wphys:E×E→DirectionSphere E),
      Measurable D → Measurable w₀ →
      (∀ᵐ z ∂ctx₁.measure.prod ctx₂.measure,0≤Dphys z) →
      (∀ᵐ z ∂ctx₁.measure.prod ctx₂.measure,
        let f := shellCellFrame p (F.symm z.1,G.symm z.2)
        D f=Dphys z ∧ w₀ f=(wphys z:E)) →
    let R := (2:ℝ)^N
    let σ := (ctx₁.s:ℝ)/N
    let Z := (2:ℝ)^ctx₁.s
    let Bdiam := Real.sqrt ((n+2:ℕ):ℝ)*ctx₁.cube.side
    let Pparent := (p.1*p.2.1)⁻¹
    let phys := p.1*p.2.1
    ∀ (lossThreshold:ℕ) (err ctest aperture Aw Jtest TA TB TAp TBp Ttarget β eprof loss₁ loss₂ sep dmin dmax:ℝ),
      0≤err → 0<ctest → ctest≤1/2 → 0<aperture → aperture≤1 →
      1≤Aw → Ccap≤Aw → 3*Bdiam≤Aw → 0<Jtest → (2:ℝ)≤Jtest →
      (((N+1)*((N+1)*2)+1:ℕ):ℝ)*CM≤ctest*Z →
      4*ctest*(MB*Bdiam)*Jtest≤Z^450 → 16*MB*Bdiam*((n+1:ℕ)+1)≤Z^20 →
      2+MB*Bdiam≤Z^470 → (16/ctx₁.cube.side+3)^(n+2)≤Z →
      CB*(Pparent^(n+2))⁻¹*(16/aperture+17)^(2*(n+2))≤R →
      ((2:ℝ)^mOrder*(2:ℝ)^mOrder)^2*(CW*CW)^2≤Z →
      Pparent^(n+2)*(4*Aw*(aperture⁻¹+5))^JB≤Z →
      2*Pparent^(n+2)*((Cinv*d₀^(-((n+1:ℕ):ℝ)/2))*((2:ℝ)^(4*(j+1)+(n+2))))^2≤Z →
      TAp+σ≤TA → TBp+4*err+σ≤TB → Ttarget+2*σ≤TAp → Ttarget+2*σ≤TBp →
      ((3*(n+2)+1:ℕ):ℝ)+TB≤(26*σ)*(JB:ℝ) →
      phys≤Z → 8*Aw^2*(5+2*aperture⁻¹^2)≤(phys*d₀)*Z^2 → phys*d₀≤2*R →
      2*(n+3:ℕ)+2+4*err+σ+TA≤32*σ*(j+1:ℕ) →
      2*(actualHighALeadingCharge (n+1) (Fintype.card (ShellWordTag S (j+1)))
        (separationMeasure (V:=ShellPairSpace E) univ) (ENNReal.ofReal Cgeom)
        (shellGnomonicEnergyCost (Module.finrank ℝ E) Md) (ENNReal.ofReal (CA*CA))).toReal≤Z →
      (∀ idx,ctx₁.tests.radius idx=suffixProjectionRadius R σ ctest idx) →
      (∀ idx,ctx₂.tests.radius idx=suffixProjectionRadius R σ ctest idx) →
      (∀ l:bCanonicalOccupiedPrefixes leaves₁ c,ctx₁.tests.good 1 ((c,c,false),l.val)⊆
        retainedPhysicalParallelGood Finset.univ Ψ p.1
          (fun v:bCanonicalOccupiedPrefixes leaves₁ c=>p.1⁻¹ • suffixPhysicalCentre ctx₁.basis ctx₁.origin (ctx₁.cube.descend v.val))
          l Bdiam (directionTestWidth R σ Jtest 1 c)
          (actualParallelThreshold R σ lossThreshold (fun g p=>profileIntervalCost ctx₁.profile p g p) 0 c:ℝ≥0∞)) →
      (∀ l:bCanonicalOccupiedPrefixes leaves₂ c,ctx₂.tests.good 1 ((c,c,false),l.val)⊆
        retainedPhysicalParallelGood Finset.univ Ψ p.1
          (fun v:bCanonicalOccupiedPrefixes leaves₂ c=>p.1⁻¹ • suffixPhysicalCentre ctx₂.basis ctx₂.origin (ctx₂.cube.descend v.val))
          l Bdiam (directionTestWidth R σ Jtest 1 c)
          (actualParallelThreshold R σ lossThreshold (fun g p=>profileIntervalCost ctx₂.profile p g p) 0 c:ℝ≥0∞)) →
      ENNReal.ofReal (R^(-err))≤ctx₁.measure (SuffixParent ctx₁.basis ctx₁.origin ctx₁.cube []) →
      ENNReal.ofReal (R^(-err))≤ctx₂.measure (SuffixParent ctx₂.basis ctx₂.origin ctx₂.cube []) →
      (∀ a≤N,∀ l:bCanonicalOccupiedPrefixes leaves₁ a,ENNReal.ofReal (R^(-mP₁ a-err))≤ctx₁.measure (SuffixParent ctx₁.basis ctx₁.origin ctx₁.cube l.val)) →
      (∀ a≤N,∀ l:bCanonicalOccupiedPrefixes leaves₂ a,ENNReal.ofReal (R^(-mP₂ a-err))≤ctx₂.measure (SuffixParent ctx₂.basis ctx₂.origin ctx₂.cube l.val)) →
      (∀ a≤N,∀ l:List (Fin (n+2)→Bool),l.length=a→ctx₁.measure (SuffixParent ctx₁.basis ctx₁.origin ctx₁.cube l)≤ENNReal.ofReal (R^(-mP₁ a+err))) →
      (∀ a≤N,∀ l:List (Fin (n+2)→Bool),l.length=a→ctx₂.measure (SuffixParent ctx₂.basis ctx₂.origin ctx₂.cube l)≤ENNReal.ofReal (R^(-mP₂ a+err))) →
      (∀ x:ActualLiteralAdmissible E (EuclideanSpace ℝ (Fin (n+1))) (n+2)
        (ActualLiteralGlobalGood ctx₁ c sep dmin dmax CM CA ctest mOrder Ncap η L pole T),
        ctx₁.fullEnergy x.val≤R^(2*ctx₁.profile x.val.frame.start-
          actualFramePotential ctx₁.profile (((n+2:ℕ):ℝ)/N) ctx₁.q x.val.frame+loss₁)) →
      (∀ x:ActualLiteralAdmissible E (EuclideanSpace ℝ (Fin (n+1))) (n+2)
        (ActualLiteralGlobalGood ctx₂ c sep dmin dmax CM CA ctest mOrder Ncap η L pole T),
        ctx₂.fullEnergy x.val≤R^(2*ctx₂.profile x.val.frame.start-
          actualFramePotential ctx₂.profile (((n+2:ℕ):ℝ)/N) ctx₂.q x.val.frame+loss₂)) →
      (∀ a,c≤a→a≤N→β-eprof≤ctx₁.profile a ∧ β-eprof≤ctx₂.profile a) →
      min (profileIntervalCost ctx₁.profile c 0 c) (profileIntervalCost ctx₂.profile c 0 c)≤β+eprof →
      0<β → 3*eprof+4*err+σ*((32*(n+2)+lossThreshold+4:ℕ):ℝ)+(loss₁+loss₂)/2≤β/4 →
      3*β/4≤Ttarget → 2≤R^(β/4) →
      (∫⁻ r in Icc (R/2) (2*R),
        ‖shellPhysicalTargetAggregate ctx₁.measure ctx₂.measure Dphys
          (fun z=>m₁ z.1*star (m₂ z.2)*
            ((actualOuterPhysicalEndpointMask N ctx₁.basis ctx₁.origin ctx₁.cube ctx₁.profile ctx₁.q c 0 ctx₁.tests ctx₁.pole (z.1,wphys z):ℂ)*
             (actualOuterPhysicalEndpointMask N ctx₂.basis ctx₂.origin ctx₂.cube ctx₂.profile ctx₂.q c 0 ctx₂.tests ctx₂.pole (z.2,wphys z):ℂ))) (n+1) 1 r‖ₑ^2)≤
        ENNReal.ofReal (R^(-β/2)) := by
  classical
  haveI : Fact (Module.finrank ℝ E=(n+1)+1) := ⟨by simpa [Nat.add_assoc] using (Fact.out : Module.finrank ℝ E=n+2)⟩
  obtain ⟨CMa,hCMa,HAJ⟩ := actualLiteralOuter_raw_mask_jets_uniform (E:=E) (d:=n+2) (n+1) (4*(j+1)+(n+2))
  obtain ⟨CMm,hCMm,CAm,hCAm,HM⟩ := actualLiteralOuter_mixed_from_admissible_uniform
    (E:=E) (V:=EuclideanSpace ℝ (Fin (n+1))) (d:=n+2) (n+1) JB mOrder Ncap η hη hηc L pole T hpole ho hsupp
  obtain ⟨CM,hCM,CA,hCA,CW,hCW,hCMbase,hCAbase,hCWbase,HE⟩ :=
    actualLiteralOuter_endpoint_family_uniform (E:=E) (V:=EuclideanSpace ℝ (Fin (n+1))) (H:=ShellPairSpace E) (d:=n+2)
      (n+1) JB mOrder Ncap η hη hηc L pole T hpole ho hsupp (max CM₀ (max CMa CMm)) (max CA₀ CAm) CW₀
  have hCMa' : CMa≤CM := (le_max_left _ _).trans ((le_max_right _ _).trans hCMbase)
  have hCMm' : CMm≤CM := (le_max_right _ _).trans ((le_max_right _ _).trans hCMbase)
  have hCAm' : CAm≤CA := (le_max_right _ _).trans hCAbase
  refine ⟨CM,max_le hCM ((le_max_left _ _).trans hCMbase),CA,max_le hCA ((le_max_left _ _).trans hCAbase),CW,max_le hCW hCWbase,?_⟩
  intro N hN ctx₁ ctx₂ inst₁ inst₂ hbasis horigin hcube hq₁ hq₂ hqSame hs hsSame mP₁ mP₂ hModel₁ hModel₂ hProfile₁ hProfile₂
    hZero₁ hZero₂ c hc4 h20 leaves₁ leaves₂ hAE₁ hAE₂ p hp hp₁ hpε hpB hp₂ hgeom
  dsimp only
  intro hPatch₁ hPatch₂ hNorm₁ hNorm₂ hpoint₁ hpoint₂ hdom hPhase₁ hPhase₂ hΦ₁ hΦ₂
    m₁ m₂ hm₁ hm₂ hmB₁ hmB₂ Dphys wphys hDM hwM hDpos hGeomAE
  intro lossThreshold err ctest aperture Aw Jtest TA TB TAp TBp Ttarget β eprof loss₁ loss₂ sep dmin dmax
    herr hctest hctest₁ hap hap₁ hAw hcapAw hdiamAw hJtest hlevel
    hpayCount hsmall hpayGeom hpayWidth hpayTol hpayCap hpayWord hBfixed hAfixed hTA hTB hTAp hTBp hpayTB
    hPhysPay hpayA hdPay hOrder hLead hRad₁ hRad₂ hGood₁ hGood₂ hRoot₁ hRoot₂ hLower₁ hLower₂ hUpper₁ hUpper₂
    hRec₁ hRec₂ hpost hcost hβ hMargin hTarget hPayβ
  let R := (2:ℝ)^N
  let σ := (ctx₁.s:ℝ)/N
  let Z := (2:ℝ)^ctx₁.s
  let Bdiam := Real.sqrt ((n+2:ℕ):ℝ)*ctx₁.cube.side
  let Pparent := (p.1*p.2.1)⁻¹
  let phys := p.1*p.2.1
  let LD := (N-c+1)/2
  let F := actualLowPhysicalLeftCoord p hp₁.ne' hp₂.ne'
  let G := actualLowPhysicalRightCoord p hp₁.ne' hp₂.ne'
  let K₁ := literalCanonicalClassSupport ctx₁.basis ctx₁.origin ctx₁.cube leaves₁
  let K₂ := literalCanonicalClassSupport ctx₂.basis ctx₂.origin ctx₂.cube leaves₂
  let S₀ := closedBall (0:E) (1/10)
  let Nrm := literalPhysicalNormalize (E:=E) p.1 hp₁.ne'
  let ρ := ctx₁.measure.map F.symm
  let κ := ctx₂.measure.map G.symm
  let X := F.symm '' K₁
  let Y := G.symm '' K₂
  let μ := shellModelMeasure ρ X (ctx₁.mass 0)
  let ν := shellModelMeasure κ Y (ctx₂.mass 0)
  have hR:1≤R := one_le_pow₀ (by norm_num)
  have hRp:0<R := zero_lt_one.trans_le hR
  have hσ:0≤σ := by dsimp [σ]; positivity
  have hZpow:R^σ=Z := actualDyadicSlack_eq N ctx₁.s hN
  have hZ:1≤Z := one_le_pow₀ (by norm_num)
  have hZ2:2≤Z := by dsimp [Z]; simpa using pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) (show 1≤ctx₁.s by omega)
  have hc:c≤N := by omega
  have hK₁:MeasurableSet K₁ := literalCanonicalClassSupport_measurable _ _ _ _
  have hK₂:MeasurableSet K₂ := literalCanonicalClassSupport_measurable _ _ _ _
  have hSource₁ := literalCanonicalClassSupport_root ctx₁.basis ctx₁.origin ctx₁.cube leaves₁
  have hSource₂ := literalCanonicalClassSupport_root ctx₂.basis ctx₂.origin ctx₂.cube leaves₂
  have hΦM : Measurable (Φ p.1) := (hphys p.1 ⟨hp₁,by linarith only [hpε,hε]⟩).1
  have hΦM₁ : Measurable ctx₁.phase := by rw [hΦ₁]; exact hΦM
  have hΦM₂ : Measurable ctx₂.phase := by rw [hΦ₂]; exact hΦM
  have hM₁ : ctx₁.mass 0=1 := by rw [hModel₁,actualDyadicModelMass,hZero₁,neg_zero,Real.rpow_zero]
  have hM₂ : ctx₂.mass 0=1 := by rw [hModel₂,actualDyadicModelMass,hZero₂,neg_zero,Real.rpow_zero]
  have hMass₁(a:ℕ):0<ctx₁.mass a := by rw [hModel₁,actualDyadicModelMass]; positivity
  have hMass₂(a:ℕ):0<ctx₂.mass a := by rw [hModel₂,actualDyadicModelMass]; positivity
  have hA0₁ : ctx₁.profile 0=0 := by rw [hProfile₁,actualDyadicCenteredProfile,hZero₁]; simp
  have hA0₂ : ctx₂.profile 0=0 := by rw [hProfile₂,actualDyadicCenteredProfile,hZero₂]; simp
  have hRUpper₁ : ctx₁.measure (SuffixParent ctx₁.basis ctx₁.origin ctx₁.cube [])≤ENNReal.ofReal (R^err) := by
    simpa only [hZero₁,neg_zero,zero_add] using hUpper₁ 0 (Nat.zero_le N) [] rfl
  have hRUpper₂ : ctx₂.measure (SuffixParent ctx₂.basis ctx₂.origin ctx₂.cube [])≤ENNReal.ofReal (R^err) := by
    simpa only [hZero₂,neg_zero,zero_add] using hUpper₂ 0 (Nat.zero_le N) [] rfl
  obtain ⟨hPos₁,hMassU₁,hMassE₁⟩ := actualLiteralOuter_root_model_mass ctx₁ F K₁ hK₁ hAE₁ (fun x hx=>(hSource₁ x hx).2) hM₁ err hRoot₁ hRUpper₁
  obtain ⟨hPos₂,hMassU₂,hMassE₂⟩ := actualLiteralOuter_root_model_mass ctx₂ G K₂ hK₂ hAE₂ (fun x hx=>(hSource₂ x hx).2) hM₂ err hRoot₂ hRUpper₂
  have hKmass' : ρ.real X*κ.real Y≤R^(2*err) := actualLiteralOuter_root_mass_product hRp hPos₁.le hPos₂.le hMassU₁ hMassU₂
  have hMassProduct : μ.real univ*ν.real univ≤R^(2*err) := by
    change (shellModelMeasure ρ X (ctx₁.mass 0)).real univ*(shellModelMeasure κ Y (ctx₂.mass 0)).real univ≤_
    rw [hMassE₁,hMassE₂]
    exact hKmass'
  have hKratio : (ρ.real X*κ.real Y)/(ctx₁.mass 0*ctx₂.mass 0)≤R^(2*err) := by rw [hM₁,hM₂,mul_one,div_one]; exact hKmass'
  haveI : IsFiniteMeasure ρ := Measure.isFiniteMeasure_map _ _
  haveI : IsFiniteMeasure κ := Measure.isFiniteMeasure_map _ _
  haveI : IsFiniteMeasure μ := shellModelMeasure_finite ρ X _
  haveI : IsFiniteMeasure ν := shellModelMeasure_finite κ Y _
  have hμeq : μ=ρ := actualLiteralOuter_model_map_root ctx₁ F K₁ hAE₁ hM₁
  have hνeq : ν=κ := actualLiteralOuter_model_map_root ctx₂ G K₂ hAE₂ hM₂
  have hμ : ∀ᵐ x ∂μ,x∈closedBall (0:E) Rloc := by
    rw [hμeq]
    apply (ae_map_iff F.symm.measurable.aemeasurable isClosed_closedBall.measurableSet).mpr
    exact hAE₁.mono (fun x hx=>hPatch₁ x hx)
  have hν : ∀ᵐ y ∂ν,y∈closedBall (0:E) Rloc := by
    rw [hνeq]
    apply (ae_map_iff G.symm.measurable.aemeasurable isClosed_closedBall.measurableSet).mpr
    exact hAE₂.mono (fun x hx=>hPatch₂ x hx)
  have hDD : Measurable (fun z=>D (shellCellFrame p z)) := hDM.comp (shellCellFrame_measurable p)
  have hDposA : ∀ᵐ z ∂μ.prod ν,0≤D (shellCellFrame p z) := by
    rw [hμeq,hνeq]
    change ∀ᵐ z ∂(ctx₁.measure.map F.symm).prod (ctx₂.measure.map G.symm),0≤D (shellCellFrame p z)
    rw [Measure.map_prod_map _ _ F.symm.measurable G.symm.measurable]
    apply (ae_map_iff (F.symm.measurable.prodMap G.symm.measurable).aemeasurable (hDD measurableSet_Ici)).mpr
    filter_upwards [hDpos,hGeomAE] with z hz heq
    change 0≤D (shellCellFrame p (F.symm z.1,G.symm z.2))
    rw [heq.1]
    exact hz
  have hFn (x:E) : shellGraphLeftCoord p hp₂.ne' x=Nrm (F x) := by
    change shellGraphLeftCoord p hp₂.ne' x=(0:E)+p.1⁻¹ • F x
    rw [zero_add,actualLowPhysicalLeftCoord_apply,shellGraphLeftCoord_apply,smul_smul,inv_mul_cancel₀ hp₁.ne',one_smul]
  have hGn (x:E) : shellGraphRightCoord p hp₂.ne' x=Nrm (G x) := by
    change shellGraphRightCoord p hp₂.ne' x=(0:E)+p.1⁻¹ • G x
    rw [zero_add,actualLowPhysicalRightCoord_apply,shellGraphRightCoord_apply,smul_smul,inv_mul_cancel₀ hp₁.ne',one_smul]
  have hXS : ∀ x∈X,shellGraphLeftCoord p hp₂.ne' x∈S₀ := by
    rintro x ⟨y,hy,rfl⟩
    rw [hFn,F.apply_symm_apply]
    exact hNorm₁ y hy
  have hYS : ∀ x∈Y,shellGraphRightCoord p hp₂.ne' x∈S₀ := by
    rintro x ⟨y,hy,rfl⟩
    rw [hGn,G.apply_symm_apply]
    exact hNorm₂ y hy
  obtain ⟨_,hLD,_,_,hYlen,_,hLnum⟩ := actualLiteralOuter_lengths N c ctx₁.s hc4 h20
  obtain ⟨hXscale,hY,hYX,hL0,hLX,hτeq,hτ,hcap,hcap₁,hW,hWmask,hcapW,hsmall',hDr,hDa,hxyD,hWidth,k,hk,hkPay⟩ :=
    actualLiteralOuter_geometry_packet N ctx₁.s c 0 n hN hc4 h20 ctx₁.cube.pos (mul_nonneg (Real.sqrt_nonneg _) ctx₁.cube.pos.le)
      hMB hctest hap hap₁ hAw hCcap hcapAw hdiamAw hJtest hlevel hsmall hpayGeom hpayWidth
  let Yscale := (2:ℝ)^c
  let Xscale := (2:ℝ)^(N-c)
  let Lscale := (2:ℝ)^LD
  let τ := Z^30/Yscale
  let cap := rejectionCapRadius Z Yscale aperture
  let W := Aw*(1+rejectionSymbolBudget Z Lscale+cap⁻¹+Yscale/Z^30)
  let qinv := 1/Z^16
  obtain ⟨_,hq0,hq1,hqcontract,hcontract,hbudget,hWpow,hLoss⟩ :=
    actualLiteralOuter_A_numeric_nonunit N ctx₁.s c LD (n+1) j hN hc h20 hYlen (hLnum hs)
      hd₀ hap hAw herr (mul_pos hp₁ hp₂) hPhysPay hpayA hdPay hOrder
      (μ.real univ*ν.real univ) (by positivity) hMassProduct
  have hRad₂' : ∀ idx,ctx₂.tests.radius idx=suffixProjectionRadius R ((ctx₂.s:ℝ)/N) ctest idx := by simpa only [hsSame] using hRad₂
  have hpayCount₂ : (((N+1)*((N+1)*2)+1:ℕ):ℝ)*CM≤ctest*(2:ℝ)^ctx₂.s := by simpa only [hsSame] using hpayCount
  obtain ⟨hDscale₁,hRadius₁,hBudget₁⟩ := actualLiteralOuter_mask_scale ctx₁.tests ctx₁.profile ctx₁.q N c ctx₁.s LD
    hq₁ hN hc hc4 hLD hctest hctest₁ (zero_le_one.trans hCM) hRad₁ hpayCount
  obtain ⟨hDscale₂,hRadius₂,hBudget₂⟩ := actualLiteralOuter_mask_scale ctx₂.tests ctx₂.profile ctx₂.q N c ctx₂.s LD
    hq₂ hN hc hc4 hLD hctest hctest₁ (zero_le_one.trans hCM) hRad₂' hpayCount₂
  let Dscale := ctest⁻¹*directionTestScale R σ LD
  have hBudA₁ : max 1 ((outerMaskDescriptors ctx₁.profile ctx₁.q N c).card:ℝ)*CMa*Dscale≤W :=
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hCMa' (by positivity)) (zero_le_one.trans hDscale₁)).trans
      (hBudget₁.trans hWmask)
  have hBudA₂ : max 1 ((outerMaskDescriptors ctx₂.profile ctx₂.q N c).card:ℝ)*CMa*Dscale≤W :=
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hCMa' (by positivity)) (zero_le_one.trans hDscale₁)).trans
      ((by simpa only [hsSame] using hBudget₂ : max 1 ((outerMaskDescriptors ctx₂.profile ctx₂.q N c).card:ℝ)*CM*Dscale≤rejectionSymbolBudget Z Lscale).trans hWmask)
  let u₁ := fun (tag:ShellWordTag S (j+1)) (ξ:ShellPairSpace E)=>
    actualLiteralOuterLiftEndpoint ctx₁ F (η tag.1) (L tag.1) (pole tag.1) (T tag.1)
      (endpointWordSplits tag.2.2.1.1.toList)[tag.2.2.2].1 W CA m₁ shellEmbedLeft ξ
  let u₂ := fun (tag:ShellWordTag S (j+1)) (ξ:ShellPairSpace E)=>
    actualLiteralOuterLiftEndpoint ctx₂ G (η tag.1) (L tag.1) (pole tag.1) (T tag.1)
      (endpointWordSplits tag.2.2.1.1.toList)[tag.2.2.2].2 W CA m₂ shellEmbedRight (-ξ)
  have HOut₁ (tag:ShellWordTag S (j+1)) (ξ:ShellPairSpace E) :=
    HE ctx₁ hN hq₁ c 0 LD hc hc4 hLD ctest hctest hctest₁ hRad₁ hpayCount tag.1 F
      (endpointWordSplits tag.2.2.1.1.toList)[tag.2.2.2].1 (hWords tag).1 W W CA hW hW le_rfl hWmask hWmask
      m₁ hm₁ hmB₁ shellEmbedLeft shellEmbedLeft_measurable ξ
  have HOut₂ (tag:ShellWordTag S (j+1)) (ξ:ShellPairSpace E) :=
    HE ctx₂ hN hq₂ c 0 LD hc hc4 hLD ctest hctest hctest₁ hRad₂' hpayCount₂ tag.1 G
      (endpointWordSplits tag.2.2.1.1.toList)[tag.2.2.2].2 (hWords tag).2 W W CA hW hW le_rfl
      (by simpa only [hsSame] using hWmask) (by simpa only [hsSame] using hWmask)
      m₂ hm₂ hmB₂ shellEmbedRight shellEmbedRight_measurable (-ξ)
  let E₁ := 2*ctx₁.profile c-intervalPotential ctx₁.profile (((n+2:ℕ):ℝ)/N) (10*ctx₁.q) c N+loss₁
  let E₂ := 2*ctx₂.profile c-intervalPotential ctx₂.profile (((n+2:ℕ):ℝ)/N) (10*ctx₂.q) c N+loss₂
  let Hchild := R^((E₁+E₂)/2+σ)
  have hChild (tag:ShellWordTag S (j+1)) (ξ:ShellPairSpace E) (v:bCanonicalParentPrefixes leaves₁ 0 c []) (w:bCanonicalParentPrefixes leaves₂ 0 c []) :
      shellNamedH ctx₁.measure ctx₂.measure (SuffixParent ctx₁.basis ctx₁.origin ctx₁.cube v.val)
      (SuffixParent ctx₂.basis ctx₂.origin ctx₂.cube w.val) (ctx₁.mass c) (ctx₂.mass c) ctx₁.phase ctx₂.phase
        (actualLiteralOuterLiftSymbol ctx₁ c 0 (u₁ tag ξ)) (actualLiteralOuterLiftSymbol ctx₂ c 0 (u₂ tag ξ))
        (n+2) ((2:ℝ)^c) R≤ENNReal.ofReal Hchild := by
    have hvlen := bCanonicalParent_length leaves₁ 0 c hc [] v
    have hwlen := bCanonicalParent_length leaves₂ 0 c hc [] w
    have hvpos : 0<ctx₁.measure.real (SuffixParent ctx₁.basis ctx₁.origin ctx₁.cube v.val) := by
      rw [Measure.real_def,ENNReal.toReal_pos_iff]
      exact ⟨(ENNReal.ofReal_pos.mpr (by positivity)).trans_le (hLower₁ c hc (bCanonicalParentEmbedding leaves₁ 0 c [] v)),measure_lt_top _ _⟩
    have hwpos : 0<ctx₂.measure.real (SuffixParent ctx₂.basis ctx₂.origin ctx₂.cube w.val) := by
      rw [Measure.real_def,ENNReal.toReal_pos_iff]
      exact ⟨(ENNReal.ofReal_pos.mpr (by positivity)).trans_le (hLower₂ c hc (bCanonicalParentEmbedding leaves₂ 0 c [] w)),measure_lt_top _ _⟩
    have hAdm₁ := (HOut₁ tag ξ).2.2.2.2.2
    have hAdm₂ := (HOut₂ tag ξ).2.2.2.2.2
    exact HM hN ctx₁ ctx₂ hsSame c 0 hc hq₁ hq₂ v.val w.val hvlen hwlen (u₁ tag ξ) (u₂ tag ξ)
      (zero_lt_one.trans_le hW) (zero_lt_one.trans_le hW) (hWords tag).1 (hWords tag).2 CM CA ctest CW hCMm' hCAm'
      hctest hctest₁ hCW hRad₁ hRad₂' hpayWord hAdm₁ hAdm₂ K₁ K₂ hK₁ hK₂ hAE₁ hAE₂
      isClosed_closedBall.measurableSet Nrm Nrm hU hΨ p.1 hdom hΦM₁ hΦM₂
      (fun x hx=>hNorm₁ x hx.2) (fun x hx=>hNorm₂ x hx.2) (fun q x hx=>hPhase₁ q x hx.2) (fun q x hx=>hPhase₂ q x hx.2)
      (hMass₁ c) (hMass₂ c) (HOut₁ tag ξ).1 (HOut₂ tag ξ).1
      (fun l q=>(HOut₁ tag ξ).2.2.2.2.1 v.val l q) (fun l q=>(HOut₂ tag ξ).2.2.2.2.1 w.val l q) E₁ E₂
      (fun l=>actualLiteralOuter_global_start_bound ctx₁ c hc sep dmin dmax CM CA ctest mOrder Ncap η L pole T loss₁ hRec₁
        v.val hvlen hvpos _ (hAdm₁ l))
      (fun l=>actualLiteralOuter_global_start_bound ctx₂ c hc sep dmin dmax CM CA ctest mOrder Ncap η L pole T loss₂ hRec₂
        w.val hwlen hwpos _ (hAdm₂ l))
  let I₁ := mP₁ c-mP₁ 0
  let I₂ := mP₂ c-mP₂ 0
  let dstep := ((n+2:ℕ):ℝ)*(c:ℝ)/N
  let childScale := (R/(2:ℝ)^c)^(n+2)
  let A₁ := ctx₁.profile c
  let A₂ := ctx₂.profile c
  let bcost₁ := profileIntervalCost ctx₁.profile c 0 c
  let bcost₂ := profileIntervalCost ctx₂.profile c 0 c
  let lossD := σ*((32*(n+2)+lossThreshold+2:ℕ):ℝ)
  let threshold₁ := actualParallelThreshold R σ lossThreshold (fun g p=>profileIntervalCost ctx₁.profile p g p) 0 c
  let threshold₂ := actualParallelThreshold R σ lossThreshold (fun g p=>profileIntervalCost ctx₂.profile p g p) 0 c
  have hL₁ (v:bCanonicalParentPrefixes leaves₁ 0 c []) :=
    hLower₁ c hc (bCanonicalParentEmbedding leaves₁ 0 c [] v)
  have hL₂ (v:bCanonicalParentPrefixes leaves₂ 0 c []) :
      ENNReal.ofReal (R^(-mP₂ c-err))≤ctx₂.measure (SuffixParent ctx₁.basis ctx₁.origin ctx₁.cube v.val) := by
    rw [←hbasis,←horigin,←hcube]
    exact hLower₂ c hc (bCanonicalParentEmbedding leaves₂ 0 c [] v)
  have hU₂ : ctx₂.measure (SuffixParent ctx₁.basis ctx₁.origin ctx₁.cube [])≤ENNReal.ofReal (R^(-mP₂ 0+err)) := by
    rw [←hbasis,←horigin,←hcube]
    exact hUpper₂ 0 (Nat.zero_le N) [] rfl
  obtain ⟨_,_,hCount,hRatio,hA₁,hA₂,hScale,hChildScalePos⟩ :=
    actualLiteralOuter_distinct_model_packet hN c hc ctx₁.measure ctx₂.measure ctx₁.basis ctx₁.origin ctx₁.cube
      leaves₁ leaves₂ mP₁ mP₂ err hL₁ hL₂ (hUpper₁ 0 (Nat.zero_le N) [] rfl) hU₂
  have hRatio' : (ctx₁.mass c*ctx₂.mass c)/(ctx₁.mass 0*ctx₂.mass 0)=R^(-I₁)*R^(-I₂) := by
    simp only [hModel₁,hModel₂]
    exact hRatio
  have hA₁' : A₁=I₁-dstep/2 := by
    have HH : ctx₁.profile c-ctx₁.profile 0=I₁-dstep/2 := by simpa only [hProfile₁] using hA₁
    simpa only [A₁,hA0₁,sub_zero] using HH
  have hA₂' : A₂=I₂-dstep/2 := by
    have HH : ctx₂.profile c-ctx₂.profile 0=I₂-dstep/2 := by simpa only [hProfile₂] using hA₂
    simpa only [A₂,hA0₂,sub_zero] using HH
  have hDegree₁ : ((threshold₁*(2*k+1)^(n+2):ℕ):ℝ)≤R^(bcost₁+lossD) := by
    have H := actualLiteralOuter_degree_both ctx₁.profile ctx₂.profile (n+2) ctx₁.s c lossThreshold k hR hσ hZpow hs
      ctx₁.cube.pos (by rw [hZpow]; exact hpayTol) (by rw [hZpow]; exact hkPay)
    exact H.1
  have hDegree₂ : ((threshold₂*(2*k+1)^(n+2):ℕ):ℝ)≤R^(bcost₂+lossD) := by
    have H := actualLiteralOuter_degree_both ctx₁.profile ctx₂.profile (n+2) ctx₁.s c lossThreshold k hR hσ hZpow hs
      ctx₁.cube.pos (by rw [hZpow]; exact hpayTol) (by rw [hZpow]; exact hkPay)
    exact H.2
  have hPpos : 0<Pparent := inv_pos.mpr (mul_pos hp₁ hp₂)
  have hYR : Yscale≤R := pow_le_pow_right₀ (by norm_num) hc
  have hCapCost : CB*(R/Pparent)^(n+2)*(16/cap+1)^(2*(n+2))≤R^((3*(n+2)+1:ℕ):ℝ) := by
    have HH := actualLiteralOuter_cap_residual_nonunit (n+2) (R:=R) (Z:=Z) (Y:=Yscale) (aperture:=aperture)
      (CB:=CB) (P:=Pparent) (dstep:=0) (childScale:=(R/Pparent)^(n+2))
      hR hZ hY hYR hap hCB hPpos (by simp) hpayCap
    simpa only [Real.rpow_zero,mul_one] using HH
  let Cres := ((Cinv*d₀^(-((n+1:ℕ):ℝ)/2))*((2:ℝ)^(4*(j+1)+(n+2))))^2
  obtain ⟨hBres,hAres⟩ := actualLiteralOuter_residual_numeric (n+2) JB hR hPpos (by positivity : 0≤R^(2*err))
    (le_rfl : R^(2*err)≤R^(2*err)) (sq_nonneg _) (zero_le_one.trans hAw) hap
    (by rw [hZpow]; exact hBfixed) (by rw [hZpow]; exact hAfixed) hTA hTB
  have hJet₁ (x w:E) (hw:‖w‖=1) (k:ℕ) (hk:k≤4*(j+1)+(n+2)) :=
    HAJ ctx₁ c 0 Dscale W hDscale₁ hRadius₁ hBudA₁ F m₁ hmB₁ x w hw k hk
  have hJet₂ (x w:E) (hw:‖w‖=1) (k:ℕ) (hk:k≤4*(j+1)+(n+2)) :=
    HAJ ctx₂ c 0 Dscale W hDscale₁ (by simpa only [hsSame] using hRadius₂) hBudA₂ G m₂ hmB₂ x w hw k hk
  have HPay := actualLiteralOuter_high_AB_paid n j JB Ncap ε d₀ Cinv Cgeom MB εB CB Ccap hε
    pole T S η L hη hηc hpole ho hL hsupp Md w₀ Φ Ψ D Ptest K Rloc O hSphere hphys HA HB
    p hp hp₁ hpε hpB hp₂ hgeom hN ctx₁ ctx₂ hbasis horigin hcube c 0 hc hc4 hq₁ hq₂ leaves₁ leaves₂
    K₁ K₂ hK₁ hK₂ hAE₁ hAE₂ hSource₁ hSource₂ hΦ₁ hΦ₂ hM₁ hM₂ (hMass₁ c) (hMass₂ c) m₁ m₂ hm₁ hm₂
    W qinv (16*σ) ((n+3:ℕ):ℝ) (2+4*err+σ) TA CA CA hW (zero_lt_one.trans_le hCA) (zero_lt_one.trans_le hCA)
    hq0 hq1 τ cap σ Xscale Yscale Lscale aperture Aw Jtest ctest threshold₁ threshold₂ k k
    I₁ I₂ dstep A₁ A₂ bcost₁ bcost₂ (4*err) lossD Hchild childScale ((3*(n+2)+1:ℕ):ℝ) TB (R^(2*err))
    (by dsimp [Hchild]; positivity) hChildScalePos (by positivity) Ttarget TAp TBp
    hμ hν hXS hYS hpoint₁ hpoint₂ hqcontract hcontract hbudget hWpow hLoss hJet₁ hJet₂
    (fun tag ξ=>⟨(HOut₁ tag ξ).1,(HOut₁ tag ξ).2.1,(HOut₁ tag ξ).2.2.1,(HOut₁ tag ξ).2.2.2.1⟩)
    (fun tag ξ=>⟨(HOut₂ tag ξ).1,(HOut₂ tag ξ).2.1,(HOut₂ tag ξ).2.2.1,(HOut₂ tag ξ).2.2.2.1⟩)
    (by simpa only [zero_add,Nat.cast_one,threshold₁,σ,R] using hGood₁) (by simpa only [zero_add,Nat.cast_one,threshold₂,σ,R] using hGood₂) hPos₁ hPos₂ hτ hcap hcap₁ hσ hY hap hL0 hAw hJtest hctest
    (by rw [hZpow]; exact hXscale) (by rw [hZpow]; exact hYX) (by rw [hZpow]; exact hLX) (by rw [hZpow]; exact hτeq)
    (by rw [hZpow]) hcapW hsmall' hDr hDa hxyD hWidth hk hk
    hRatio' hScale rfl hKratio hCount hDegree₁ hDegree₂ hA₁' hA₂' hCapCost hpayTB hChild hDposA
    (hZpow.symm ▸ hZ2) (measure_ne_top _ _) ENNReal.ofReal_ne_top (hZpow.symm ▸ hLead) hBres (by simpa only [Nat.cast_add,Nat.cast_one] using hAres) hTAp hTBp
  have hExp : -A₁-A₂+min bcost₁ bcost₂+4*err+lossD+σ =
      -ctx₁.profile c-ctx₂.profile c+min (profileIntervalCost ctx₁.profile c 0 c) (profileIntervalCost ctx₂.profile c 0 c)+
        4*err+σ*((32*(n+2)+lossThreshold+3:ℕ):ℝ) := by
    dsimp [A₁,A₂,bcost₁,bcost₂,lossD]
    push_cast
    ring
  dsimp only at HPay
  rw [hExp] at HPay
  simp_rw [actualLiteralOuter_target_transport ctx₁ ctx₂ c 0 (n+1) F G p K₁ K₂ hAE₁ hAE₂ hM₁ hM₂
    m₁ m₂ hm₁ hm₂ Dphys wphys D w₀ hDM hwM hGeomAE]
  exact actualLiteralOuter_paid_shell_gain ctx₁.profile ctx₂.profile (((n+2:ℕ):ℝ)/N) β eprof (10*ctx₁.q) hc (by positivity)
    hA0₁ hA0₂ hpost hcost hR hβ (n+2) lossThreshold hMargin hTarget hPayβ _
    (by simpa only [Hchild,E₁,E₂,hqSame] using HPay)
end
end Falconer
