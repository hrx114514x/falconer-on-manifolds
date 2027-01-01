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
theorem actualLiteral_high_AB_shell_uniformN_envelope (n j J mOrder : ℕ)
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
        ActualLiteralPairAdmissible ctx a t p Cmask Camp c mOrder η Lchart pole T u w ∧
        ENNReal.ofReal (((2:ℝ)^a)⁻¹)*(∫⁻ r in Icc ((2:ℝ)^v/2) (2*(2:ℝ)^v),
          ‖shellPhysicalTargetAggregate μ₁ μ₂ (fun x=>Dframe (shellCellFrame κ x))
            (fun x : E×E=>a₁ (x.1,w₀ (shellCellFrame κ x))*star (a₂ (x.2,w₀ (shellCellFrame κ x))))
            (n+1) ((2:ℝ)^a) r‖ₑ^2) ≤
          ENNReal.ofReal (R^(-2*(ctx.profile p-ctx.profile a)+profileIntervalCost ctx.profile p a p+
              4*err+σ*((32*(n+2)+lossThreshold+4:ℕ):ℝ))*
            ctx.fullEnergy (.lifted a t p v i P' Q' u w)+R^(-Ttarget)) := by
  classical
  obtain ⟨CBmask,hCBmask,BCamp,hBCamp,BCword,hBCword,HBF⟩ :=
    actualLiteral_high_B_family_uniformN (E:=E) (V:=EuclideanSpace ℝ (Fin (n+1))) n J mOrder hU hΨ εA MB εB CB Ccap hMB hCB hCcap HB Ncap η hη hηc Lchart pole T hpole ho hLchart hηsupp S (j+1) hWords
  haveI : Fact (Module.finrank ℝ E=(n+1)+1) := ⟨by simpa [Nat.add_assoc] using (Fact.out : Module.finrank ℝ E=n+2)⟩
  obtain ⟨CAmask,hCAmask,HAJ⟩ :=
    actualLiteralHigh_raw_mask_jets_uniform (E:=E) (d:=n+2) (n+1) (4*(j+1)+(n+2))
  let CM := max (max CBmask CAmask) CmaskBase
  let CA := max BCamp CampBase
  let CW := max BCword CwordBase
  have hCBmask_min : CBmask≤CM := (le_max_left CBmask CAmask).trans (le_max_left _ _)
  have hCAmask_min : CAmask≤CM := (le_max_right CBmask CAmask).trans (le_max_left _ _)
  have hBCamp_min : BCamp≤CA := le_max_left _ _
  have hBCword_min : BCword≤CW := le_max_left _ _
  have hCM : 1≤CM := hCBmask.trans hCBmask_min
  have hCA : 1≤CA := hBCamp.trans hBCamp_min
  have hCW : 0≤CW := hBCword.trans hBCword_min
  refine ⟨CM,max_le hCM (le_max_right _ _),CA,max_le hCA (le_max_right _ _),
    CW,max_le hCW (le_max_right _ _),?_⟩
  intro Cmask Camp Cword hMask hAmp hWord
  have hCBmask_le : CBmask≤Cmask := hCBmask_min.trans hMask
  have hCAmask_le : CAmask≤Cmask := hCAmask_min.trans hMask
  have hBCamp_le : BCamp≤Camp := hBCamp_min.trans hAmp
  have hBCword_le : BCword≤Cword := hBCword_min.trans hWord
  have hCmask : 1≤Cmask := hCM.trans hMask
  have hCamp : 1≤Camp := hCA.trans hAmp
  have hCword : 0≤Cword := hCW.trans hWord
  intro N ctx inst hN hq hs hsq mProfile hModel hProfile e he heA heB leaves hsuppLaw hXS hPoints hdom hPhaseM hPhase hΦeq
  dsimp only
  intro lossThreshold err c aperture Aw Jtest TlossB TB TA Ttarget herr hc hc₁ hap hap₁ hAw hcapAw hdiamAw hJtest hpayCount
    hsmall hpayGeom hpayWidth hpayTol hpayCap hpayWord hpayIBP hpayT hpayResidual hTA hTB hpayA hdPay hOrder hLead hRes
    hRadius hGood hLower hUpper
    a t p v i P Q hlenP hlenQ htN hwidth hp hhalf hpv hvt hnear hlevel hPosP hPosQ κ hκ hκeq hκ₂ hscale hgeom hμ₁ hμ₂
  let R := (2:ℝ)^N
  let σ := (ctx.s:ℝ)/N
  let Z := (2:ℝ)^ctx.s
  let Bdiam := Real.sqrt ((n+2:ℕ):ℝ)*ctx.cube.side
  let s₀ := actualNamedActiveDescriptors ctx.profile ctx.q N a t a
  let L := actualDescentActiveLength ctx.profile ctx.q N a t a
  let Dscale := c⁻¹*directionTestScale R σ L
  let Yscale := (2:ℝ)^(p-a)
  let Lscale := (2:ℝ)^L
  let W := Aw*(1+rejectionSymbolBudget Z Lscale+(rejectionCapRadius Z Yscale aperture)⁻¹+Yscale/Z^30)
  let KB := R^(-2*(ctx.profile p-ctx.profile a)+profileIntervalCost ctx.profile p a p+
              4*err+σ*((32*(n+2)+lossThreshold+3:ℕ):ℝ))
  let EB := R^(-TB)
  have hR : 1≤R := one_le_pow₀ (by norm_num)
  have hRp : 0<R := zero_lt_one.trans_le hR
  have hZpow : R^σ=Z := actualDyadicSlack_eq N ctx.s hN
  have hσ : 0≤σ := by dsimp [σ]; positivity
  have hZ : 1≤Z := one_le_pow₀ (by norm_num)
  have hZ2 : 2≤Z := by dsimp [Z]; simpa using pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) (show 1≤ctx.s by omega)
  obtain ⟨hap',hmem,hva,hvp,hpa,hL,h2L,hmax⟩ :=
    actual_high_B_lifted_margins ctx.profile hq hsq htN hwidth hp hhalf hpv hvt hnear
  have hcard : s₀.card≤(N+1)*((N+1)*2) :=
    (Finset.card_le_card (Finset.filter_subset _ _)).trans (listedMaskDescriptors_card ctx.profile ctx.q N a t)
  have hCountPay : max 1 (s₀.card:ℝ)*Cmask≤c*R^σ := by
    rw [hZpow]
    refine le_trans (mul_le_mul_of_nonneg_right (max_le ?_ (by exact_mod_cast hcard)) (zero_le_one.trans hCmask)) hpayCount
    exact_mod_cast (show 1≤(N+1)*((N+1)*2) by exact Nat.one_le_iff_ne_zero.mpr (by positivity))
  obtain ⟨hDscale,hradius,hmask⟩ :=
    actualDescriptor_symbol_budget ctx.tests s₀ L hR hσ hc hc₁ (zero_le_one.trans hCmask) hRadius hmax hCountPay
  have hmask' : max 1 (s₀.card:ℝ)*Cmask*Dscale≤rejectionSymbolBudget Z Lscale := by
    simpa [Z,Lscale,Dscale,←hZpow] using hmask
  obtain ⟨hW,hWmask,_,_⟩ := actualB_joint_W_selection hZ (show 0<Yscale by positivity) (show 0≤Lscale by positivity) hap
    hAw hCcap hcapAw (Bdiam:=Bdiam) (mul_nonneg (Real.sqrt_nonneg _) ctx.cube.pos.le) hdiamAw hmask'
  have hpayCountB : (((N+1)*((N+1)*2):ℕ):ℝ)*CBmask≤c*Z :=
    (mul_le_mul_of_nonneg_left hCBmask_le (by positivity)).trans hpayCount
  have hmaskB : max 1 (s₀.card:ℝ)*CBmask*Dscale≤W :=
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hCBmask_le (by positivity))
      (zero_le_one.trans hDscale)).trans hWmask
  have hmaskA : max 1 (s₀.card:ℝ)*CAmask*Dscale≤W :=
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hCAmask_le (by positivity))
      (zero_le_one.trans hDscale)).trans hWmask
  have hκ₁ : 0<κ.1 := hκeq.symm ▸ he
  have hκε : κ.1≤εA/2 := hκeq.symm ▸ heA
  have hMp (k:ℕ) : 0<ctx.mass k := by rw [hModel]; unfold actualDyadicModelMass; positivity
  let F := actualLowPhysicalLeftCoord κ hκ₁.ne' hκ₂.ne'
  let G := actualLowPhysicalRightCoord κ hκ₁.ne' hκ₂.ne'
  let X := SuffixParent ctx.basis ctx.origin ctx.cube P
  let Y := SuffixParent ctx.basis ctx.origin ctx.cube Q
  let μ₁ := shellModelMeasure (ctx.measure.map F.symm) (F.symm '' X) (ctx.mass a)
  let μ₂ := shellModelMeasure (ctx.measure.map G.symm) (G.symm '' Y) (ctx.mass a)
  have hUpperP : ctx.measure.real X≤ctx.mass a*R^err := by
    rw [hModel,actualDyadicModelMass,←Real.rpow_add hRp]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top (hUpper a (hap'.le.trans (hpv.trans (hvt.trans htN))) P hlenP)).trans_eq
      (ENNReal.toReal_ofReal (by positivity))
  have hUpperQ : ctx.measure.real Y≤ctx.mass a*R^err := by
    rw [hModel,actualDyadicModelMass,←Real.rpow_add hRp]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top (hUpper a (hap'.le.trans (hpv.trans (hvt.trans htN))) Q hlenQ)).trans_eq
      (ENNReal.toReal_ofReal (by positivity))
  have hMassProd : μ₁.real univ*μ₂.real univ≤R^(2*err) := by
    dsimp only [μ₁,μ₂]
    rw [shellModelMeasure_map_real_univ _ _ _ (hMp a),shellModelMeasure_map_real_univ _ _ _ (hMp a)]
    rw [div_mul_div_comm]
    simpa [two_mul] using actualB_model_mass_loss hRp (hMp a) (hMp a) hPosP.le hPosQ.le hUpperP hUpperQ
  let qinv := 1/Z^16
  obtain ⟨hW',hq0,hq1,hqδ,hcontract,hord,hWpow,hLoss⟩ :=
    actual_high_joint_A_numeric N ctx.s a p v L (n+1) j hN hap'.le hpv (hvt.trans htN) hva hpa h2L
      hd₀ hap hAw herr (mul_pos hκ₁ hκ₂) hscale hpayA hdPay hOrder (μ₁.real univ*μ₂.real univ)
      (mul_nonneg measureReal_nonneg measureReal_nonneg) hMassProd
  have hjet (H:E→E) (x w:E) (hw:‖w‖=1) (k:ℕ) (hk:k≤4*(j+1)+(n+2)) :
      ‖iteratedFDeriv ℝ k (fun q=>(actualLowPhysicalEndpointMask N ctx.basis ctx.origin ctx.cube
        ctx.profile ctx.q a t i ctx.tests ctx.pole (H x,q):ℂ)) w‖≤W^k :=
    HAJ ctx hq a t i Dscale W hDscale hradius hmaskA H x w hw k hk
  have hpayWordB : ((2:ℝ)^mOrder*(2:ℝ)^mOrder)^2*(BCword*BCword)^2≤Z := by
    refine le_trans ?_ hpayWord
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mul_nonneg hBCword hBCword)
      (mul_le_mul hBCword_le hBCword_le hBCword hCword) 2) (by positivity)
  have hBfamily := HBF ctx hN hq hs hsq mProfile hModel hProfile e he heA heB leaves hsuppLaw hXS hPoints hdom hPhaseM hPhase lossThreshold err c aperture Aw Jtest TlossB TB herr hc hc₁ hap hap₁ hAw hcapAw hdiamAw hJtest hpayCountB
    hsmall hpayGeom hpayWidth hpayTol hpayCap hpayWordB hpayIBP hpayT hpayResidual hRadius hGood hLower hUpper
    a t p v i P Q hlenP hlenQ htN hwidth hp hhalf hpv hvt hnear hlevel hPosP hPosQ F G W Camp Camp hW hBCamp_le hBCamp_le hmaskB
  have hΦ' : ctx.phase=Φ κ.1 := by rw [hκeq]; exact hΦeq
  let Bexp := -2*(ctx.profile p-ctx.profile a)+profileIntervalCost ctx.profile p a p+
              4*err+σ*((32*(n+2)+lossThreshold+3:ℕ):ℝ)
  let Cres := ((Cinv*d₀^(-((n+1:ℕ):ℝ)/2))*((2:ℝ)^(4*(j+1)+(n+2))))^2
  have hLead' : 2*(actualHighALeadingCharge (n+1) (Fintype.card (ShellWordTag S (j+1)))
      (separationMeasure (V:=ShellPairSpace E) univ) (ENNReal.ofReal Cgeom)
      (shellGnomonicEnergyCost (Module.finrank ℝ E) Md) (ENNReal.ofReal (Camp*Camp))).toReal≤R^σ :=
    hZpow.symm ▸ hLead
  have hRes' : 2*Cres≤R^σ := hZpow.symm ▸ hRes
  obtain ⟨P',Q',u,w,hP,hQ,hPpre,hQpre,hPair,hPay⟩ :=
    actualLiteralNamedHigh_A_paid (n+1) j N Ncap ctx εA d₀ Cinv Cgeom pole T S η Lchart Md w₀ Φ Dframe Ptest K Rloc hA
      hη hηc hηsupp κ hκ hκ₁ hκε hκ₂ hgeom a t p v i hq hwidth htN hp hhalf hpv hvt hnear hscale hΦ' hPhaseM
      P Q (hMp a) (hMp p) W qinv (16*σ) ((n+3:ℕ):ℝ) (2+4*err) TA Camp Cmask c Bexp TB Ttarget mOrder hW
      hq0 hq1 (by simpa only [neg_mul] using hqδ) hcontract hord hWpow (zero_lt_one.trans_le hCamp)
      (zero_le_one.trans hCmask) hc hWords hWmask (hZpow.symm ▸ hZ2) hTA hTB hLead' hRes'
      hμ₁ hμ₂ hLoss
      (fun x w hw k hk=>by simpa using hjet F x w hw k hk)
      (fun x w hw k hk=>by simpa using hjet G x w hw k hk) hBfamily
  refine ⟨P',Q',u,w,hP,hQ,hPpre,hQpre,hPair,?_⟩
  have hExp : Bexp+σ= -2*(ctx.profile p-ctx.profile a)+profileIntervalCost ctx.profile p a p+
              4*err+σ*((32*(n+2)+lossThreshold+4:ℕ):ℝ) := by
    dsimp [Bexp]
    push_cast
    ring
  rw [←hExp]
  exact hPay
end
end Falconer
