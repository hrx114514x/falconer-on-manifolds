import Falconer.ActualLiteralHighABRepathPositiveEnvelope
import Falconer.ActualLiteralPositiveHighLowUniform
import Falconer.ActualLiteralGlobalGoodTransitions
import Falconer.ActualLiteralHighGeometryPacket
import Falconer.ActualLiteralSuffixRelationMeasurable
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
theorem actualLiteral_global_high_low_uniformN_envelope (n j J mOrder : ℕ)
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
    ∃ CM≥max 1 CmaskBase,∃ CA≥max 1 CampBase,∃ CW≥max 0 CwordBase,∃ Cstar≥(0:ℝ),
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
    ∀ (base:ℕ) (sep dmin dmax γ Bmax Cmetric common expensive Tpay:ℝ)
      (hdmin:0<dmin) (hdmax:0<dmax) (hγ:0<γ) (hsep:2*Rloc+γ≤sep)
      (hRloc:Bdiam≤Rloc) (he1:e≤1) (hCmetric:0≤Cmetric) (hBmax:Cmetric*dmax≤Bmax)
      (hroot:suffixPhysicalCube ctx.basis ctx.origin ctx.cube⊆closedBall (0:E) (e/160))
      (hPtest:∀ κ∈actualLiteralHighPtest (E:=E) Rloc γ Bmax,∀ hκeq:κ.1=e,∀ hκ₂:0<κ.2.1,
        let F := actualLowPhysicalLeftCoord κ (by rw [hκeq];exact he.ne') hκ₂.ne'
        let G := actualLowPhysicalRightCoord κ (by rw [hκeq];exact he.ne') hκ₂.ne'
        (∀ u∈closedBall (0:E) Rloc,∀ v∈closedBall (0:E) Rloc,
          F u∈closedBall (0:E) (e/80) ∧ G v∈closedBall (0:E) (e/80) ∧ F u≠G v)→κ∈Ptest)
      (hK:retainedCompactSegments (closedBall (0:E) (1/80)) (2*(1/80:ℝ))⊆K)
      (hdepth:∀ a≥base,((2:ℝ)^a)⁻¹≤e ∧ ((2:ℝ)^a)⁻¹*Rloc≤e/160)
      (hDist:∀ x∈suffixPhysicalCube ctx.basis ctx.origin ctx.cube,∀ y∈suffixPhysicalCube ctx.basis ctx.origin ctx.cube,
        dist y x≤Cmetric*ctx.distance (x,y))
      (hD:Measurable ctx.distance) (hw:Measurable ctx.direction)
      (hFrame:∀ x∈suffixPhysicalCube ctx.basis ctx.origin ctx.cube,∀ y∈suffixPhysicalCube ctx.basis ctx.origin ctx.cube,x≠y→
        Dframe (smoothPatchPhysicalMorseParameter e (x,y))=ctx.distance (x,y) ∧
        w₀ (smoothPatchPhysicalMorseParameter e (x,y))=(ctx.direction (x,y):E))
      (hDf:Measurable Dframe) (hw₀:Measurable w₀)
      (hgoodM:∀ i j,MeasurableSet (ctx.tests.good i j))
      (hCut:2*Real.pi≤ctx.cutoff) (hCutStop:dmax-dmin≤ctx.cutoff)
      (hlevelBudget:((2*N+2:ℕ):ℝ)≤Jtest)
      (hcommon:0≤common) (hbranch:2≤R^(common/2))
      (hExp:4*err+σ*((32*(n+2)+lossThreshold+5:ℕ):ℝ)+common/2≤common+expensive)
      (hTarget:Tpay+σ≤Ttarget)
      (hLowCoef:∀ a v:ℕ,v≤N→
        (2*ctx.cutoff/((2/Real.pi)^2*(dmax^(-((n+1:ℕ):ℝ)/2))^2))*
          ((dmin^(-((n+1:ℕ):ℝ)/2))^2*(1+Cstar*((v-a:ℕ):ℝ)))≤R^(common/2))
      (hHighCoef:∀ v t:ℕ,t≤N→(2*ctx.cutoff/((2/Real.pi)^2*(dmax^(-((n+1:ℕ):ℝ)/2))^2))*((t-v:ℕ):ℝ)≤R^σ)
      (a t p i:ℕ) (P Q:List (Fin (n+2)→Bool)) (hP:P.length=a) (hQ:Q.length=a)
      (ht:t≤N) (hwidth:a+100*ctx.q<t) (hp:IsSelectedRepresentative ctx.profile ctx.q N a t p) (hhalf:2*p≤a+t),
      let good := ActualLiteralGlobalGood ctx base sep dmin dmax Cmask Camp c mOrder Ncap η Lchart pole T
      ∀ (hx:good (.raw (.positive a t i P Q))),
        let x:ActualLiteralAdmissible E (EuclideanSpace ℝ (Fin (n+1))) (n+2) good :=
          ⟨.raw (.positive a t i P Q),⟨hP,hQ,show a≤t by omega⟩,hx⟩
        Nonempty (ActualLiteralLocalWitness ctx good R (R^(-Tpay)) common expensive x) := by
  classical
  obtain ⟨Cstar,hCstar,Hlow⟩ := actualLiteral_positive_high_low_uniform (E:=E) (V:=EuclideanSpace ℝ (Fin (n+1)))
  obtain ⟨CM,hCM,CA,hCA,CW,hCW,Hhigh⟩ :=
    actualLiteral_high_AB_shell_uniformN_positive_envelope (E:=E) n j J mOrder hU hΨ εA MB εB CB Ccap hMB hCB hCcap HB
      Ncap η hη hηc Lchart pole T hpole ho hLchart hηsupp S hWords d₀ Cinv Cgeom Md hd₀
      w₀ Φ Dframe Ptest K Rloc hA CmaskBase CampBase CwordBase
  refine ⟨CM,hCM,CA,hCA,CW,hCW,Cstar,hCstar,?_⟩
  intro Cmask Camp Cword hGM hGA hGW
  intro N ctx inst hN hq hs hsq mProfile hModel hProfile e he heA heB leaves hsuppLaw hXS hPoints hdom hPhaseM hPhase hΦeq
  dsimp only
  intro lossThreshold err c aperture Aw Jtest TlossB TB TA Ttarget herr hc hc₁ hap hap₁ hAw hcapAw hdiamAw hJtest hpayCount
    hsmall hpayGeom hpayWidth hpayTol hpayCap hpayWord hpayIBP hpayT hpayResidual hTA hTB hpayA hdPay hOrder hLead hRes
    hRadius hGood hLower hUpper
    base sep dmin dmax γ Bmax Cmetric common expensive Tpay hdmin hdmax hγ hSep hRloc he1 hCmetric hBmax
    hroot hPtest hK hdepth hDist hD hw hFrame hDf hw₀ hgoodM hCut hCutStop hlevelBudget hcommon hbranch hExp hTarget
    hLowCoef hHighCoef a t p i P Q hP hQ ht hwidth hp hhalf
  intro hx
  let good := ActualLiteralGlobalGood ctx base sep dmin dmax Cmask Camp c mOrder Ncap η Lchart pole T
  let R := (2:ℝ)^N
  let σ := (ctx.s:ℝ)/N
  let v := t-ctx.s
  have hR:0<R := by dsimp [R]; positivity
  have hR1:1≤R := one_le_pow₀ (by norm_num)
  have hσ : 0≤σ := by dsimp [σ]; positivity
  have ha : base≤a := hx.2.1
  have hPosP : 0<ctx.measure.real (SuffixParent ctx.basis ctx.origin ctx.cube P) := hx.2.2.1
  have hPosQ : 0<ctx.measure.real (SuffixParent ctx.basis ctx.origin ctx.cube Q) := hx.2.2.2.1
  have hsep := hx.2.2.2.2.1
  have hsepD := hx.2.2.2.2.2
  have hM : 0<ctx.mass a := by rw [hModel]; unfold actualDyadicModelMass; positivity
  have hmaxPQ : ∀ x∈SuffixParent ctx.basis ctx.origin ctx.cube P,∀ y∈SuffixParent ctx.basis ctx.origin ctx.cube Q,
      dist y x≤Bmax*(2:ℝ)^(-(a:ℝ)) := by
    intro x hx' y hy'
    have h := hDist x (ctx.cube.descend_subset P hx') y (ctx.cube.descend_subset Q hy')
    have hDmax := (hsepD (⟨x,hx'⟩,⟨y,hy'⟩)).2
    have hD' : ctx.distance (x,y)≤dmax/(2:ℝ)^a := (le_div_iff₀ (by positivity)).mpr (by simpa [mul_comm] using hDmax)
    calc
      _ ≤ Cmetric*ctx.distance (x,y) := h
      _ ≤ Cmetric*(dmax/(2:ℝ)^a) := mul_le_mul_of_nonneg_left hD' hCmetric
      _ = (Cmetric*dmax)*(2:ℝ)^(-(a:ℝ)) := by rw [Real.rpow_neg (by norm_num),Real.rpow_natCast]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hBmax (by positivity)
  obtain ⟨κ,hκ,hκeq,hκ₂,hscale,hFsub,hGsub,hgeom,hframe⟩ :=
    actualLiteral_high_geometry_packet ctx.basis ctx.origin ctx.cube e Rloc γ sep Bmax he he1 hγ hSep hRloc hroot
      a (hdepth a ha).1 (hdepth a ha).2 P Q hP hQ hsep hmaxPQ
  have hκ₁ : κ.1≠0 := by rw [hκeq]; exact he.ne'
  let F := actualLowPhysicalLeftCoord κ hκ₁ hκ₂.ne'
  let G := actualLowPhysicalRightCoord κ hκ₁ hκ₂.ne'
  let X := SuffixParent ctx.basis ctx.origin ctx.cube P
  let Y := SuffixParent ctx.basis ctx.origin ctx.cube Q
  let μ₁ := shellModelMeasure (ctx.measure.map F.symm) (F.symm '' X) (ctx.mass a)
  let μ₂ := shellModelMeasure (ctx.measure.map G.symm) (G.symm '' Y) (ctx.mass a)
  let a₁ := fun z : E×E=>(actualLowPhysicalEndpointMask N ctx.basis ctx.origin ctx.cube ctx.profile
    ctx.q a t i ctx.tests ctx.pole (F z.1,z.2):ℂ)
  let a₂ := fun z : E×E=>(actualLowPhysicalEndpointMask N ctx.basis ctx.origin ctx.cube ctx.profile
    ctx.q a t i ctx.tests ctx.pole (G z.1,z.2):ℂ)
  have hμ₁ : ∀ᵐ x ∂μ₁,x∈closedBall (0:E) Rloc := by
    have hAE : ∀ᵐ x ∂μ₁,x∈F.symm '' X :=
      Measure.ae_smul_measure (ae_restrict_mem (F.symm.measurableSet_image.mpr (suffixPhysicalCube_measurable _ _ _))) _
    filter_upwards [hAE] with x hx'
    exact hFsub hx'
  have hμ₂ : ∀ᵐ x ∂μ₂,x∈closedBall (0:E) Rloc := by
    have hAE : ∀ᵐ x ∂μ₂,x∈G.symm '' Y :=
      Measure.ae_smul_measure (ae_restrict_mem (G.symm.measurableSet_image.mpr (suffixPhysicalCube_measurable _ _ _))) _
    filter_upwards [hAE] with x hx'
    exact hGsub hx'
  have hFrame' : ∀ x∈X,∀ y∈Y,
      let r:=shellCellFrame κ (F.symm x,G.symm y)
      Dframe r=ctx.distance (x,y) ∧ w₀ r=(ctx.direction (x,y):E) := by
    intro x hx' y hy'
    dsimp only
    rw [hframe]
    have hne : x≠y := by
      intro hxy
      have hsep' := hsep x hx' y hy'
      rw [hxy,dist_self] at hsep'
      have hsepPos : 0<sep := by linarith only [hSep,hγ,show 0≤Rloc by exact (mul_nonneg (Real.sqrt_nonneg _) ctx.cube.pos.le).trans hRloc]
      exact (not_lt_of_ge hsep') (by positivity)
    exact hFrame x (ctx.cube.descend_subset P hx') y (ctx.cube.descend_subset Q hy') hne
  have hlevel : ((i+2:ℕ):ℝ)≤Jtest := by
    have hh : i≤2*N := ActualDescentFrame.historyGood_level hx.1
    exact (by exact_mod_cast (show i+2≤2*N+2 by omega) : ((i+2:ℕ):ℝ)≤((2*N+2:ℕ):ℝ)).trans hlevelBudget
  have hLowGood : ∀ j∈Finset.Icc a v, good (.raw (.positive a j (i+1) P Q)) := by
    intro j hj
    have hj' := Finset.mem_Icc.mp hj
    exact ActualLiteralGlobalGood.positive_frequency hj'.1 (by dsimp [v] at hj'; omega) hx (by dsimp [v] at hj'; omega)
  let lossL := common/2
  let lossH := 4*err+σ*((32*(n+2)+lossThreshold+5:ℕ):ℝ)
  let KA := R^(-2*(ctx.profile p-ctx.profile a)+profileIntervalCost ctx.profile p a p+
    4*err+σ*((32*(n+2)+lossThreshold+4:ℕ):ℝ))
  let errA := R^(-Ttarget)
  let Cpar := 2*ctx.cutoff/((2/Real.pi)^2*(dmax^(-((n+1:ℕ):ℝ)/2))^2)
  have hCpar : 0≤Cpar := by
    dsimp [Cpar]
    have hCut0 : 0≤ctx.cutoff := (by positivity : 0≤2*Real.pi).trans hCut
    positivity
  have hCoefHigh : Cpar*((t-v:ℕ):ℝ)*KA≤R^(-2*(ctx.profile p-ctx.profile a)+profileIntervalCost ctx.profile p a p+lossH) := by
    calc
      _ ≤ R^σ*KA := mul_le_mul_of_nonneg_right (hHighCoef v t ht) (by dsimp [KA]; positivity)
      _ = _ := by
        unfold KA lossH
        rw [←Real.rpow_add hR]
        congr 1
        push_cast
        ring
  have hErr : Cpar*((t-v:ℕ):ℝ)*errA≤R^(-Tpay) := by
    calc
      _ ≤ R^σ*errA := mul_le_mul_of_nonneg_right (hHighCoef v t ht) (by dsimp [errA]; positivity)
      _ = R^(σ-Ttarget) := by dsimp [errA];rw [←Real.rpow_add hR]; rfl
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hR1 (by linarith only [hTarget])
  have hAhigh : ∀ l∈Finset.Ico v t,∃ P' Q':List (Fin (n+2)→Bool),∃ u w:ActualLiteralLiftedEndpoint E (EuclideanSpace ℝ (Fin (n+1))),
    P'.length=p∧Q'.length=p∧P'.take a=P∧Q'.take a=Q∧
    good (.lifted a t p (l+1) i P' Q' u w) ∧
    ENNReal.ofReal (((2:ℝ)^a)⁻¹)*(∫⁻ r in Icc ((2:ℝ)^(l+1)/2) (2*((2:ℝ)^(l+1))),
          ‖shellPhysicalTargetAggregate μ₁ μ₂ (fun z=>Dframe (shellCellFrame κ z))
            (fun z:E×E=>a₁ (z.1,w₀ (shellCellFrame κ z))*star (a₂ (z.2,w₀ (shellCellFrame κ z)))) (n+1) ((2:ℝ)^a) r‖ₑ^2)≤
       ENNReal.ofReal (KA*ctx.fullEnergy (.lifted a t p (l+1) i P' Q' u w)+errA) := by
    intro l hl
    have hl' := Finset.mem_Ico.mp hl
    have hpv : p≤l+1 := by dsimp [v] at hl'; omega
    have hvt : l+1≤t := by omega
    have hnear : t-(l+1)<ctx.s := by dsimp [v] at hl'; omega
    obtain ⟨P',Q',u,w,hP',hQ',hpreP,hpreQ,hposP,hposQ,hPair,hPay⟩ :=
      Hhigh Cmask Camp Cword hGM hGA hGW ctx hN hq hs hsq mProfile hModel hProfile e he heA heB leaves hsuppLaw hXS hPoints hdom hPhaseM hPhase hΦeq
        lossThreshold err c aperture Aw Jtest TlossB TB TA Ttarget herr hc hc₁ hap hap₁ hAw hcapAw hdiamAw hJtest hpayCount
        hsmall hpayGeom hpayWidth hpayTol hpayCap hpayWord hpayIBP hpayT hpayResidual hTA hTB hpayA hdPay hOrder hLead hRes
        hRadius hGood hLower hUpper a t p (l+1) i P Q hP hQ ht hwidth hp hhalf hpv hvt hnear hlevel hPosP hPosQ
        κ (hPtest κ hκ hκeq hκ₂ (fun u hu w hw=>⟨(hgeom u hu w hw).1,(hgeom u hu w hw).2.1,(hgeom u hu w hw).2.2.1⟩)) hκeq hκ₂ hscale (fun u hu w hw=>hK (hgeom u hu w hw).2.2.2) hμ₁ hμ₂
    have hStep : ActualNamedStep ctx.profile ctx.q ctx.s N
      (ActualLiteralFullState.raw (.positive a t i P Q) : ActualLiteralFullState E (EuclideanSpace ℝ (Fin (n+1))) (n+2)).frame
      (ActualLiteralFullState.lifted a t p (l+1) i P' Q' u w).frame .high :=
      ActualNamedStep.high hwidth ht hp hhalf hpv hvt hnear
    have hchild : good (.lifted a t p (l+1) i P' Q' u w) :=
      ActualLiteralGlobalGood.child hq hs hx hStep hposP hposQ hPair
    exact ⟨P',Q',u,w,hP',hQ',hpreP,hpreQ,hchild,hPay⟩
  exact Hlow ctx hq hs hsq good a t p i (n+1) hwidth ht hp hhalf P Q hP hQ hx hLowGood
    hM hD hw dmin dmax hdmin hdmax hsepD
    (actualLiteral_suffix_relation_measurable ctx hw hgoodM a t i P Q)
    (fun j=>actualLiteral_suffix_relation_measurable ctx hw hgoodM a j (i+1) P Q)
    hCut hCutStop κ hκ₁ hκ₂.ne' hscale Dframe hDf w₀ hw₀ hFrame' R (R^(-Tpay)) common expensive lossL lossH (common/2) KA errA
    hR (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) hbranch
    (by dsimp [lossL]; linarith only []) hExp (hLowCoef a v (by dsimp [v]; omega)) hCoefHigh hErr hAhigh
end
end Falconer
