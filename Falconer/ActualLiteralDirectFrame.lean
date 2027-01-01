import Falconer.ActualLiteralDirectConversion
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
variable {E V : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E] [HasContDiffBump E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] [SecondCountableTopology V] {N : ℕ}

/-- The concrete literal lifted direct frame: all original class
path, same-phase, model, mask, dyadic geometry and loss inputs
are named. The selected child is a true original path pair and
remaining inherited words, not a separately assigned H. -/
theorem actualLiteral_direct_lifted_frame (n J mOrder : ℕ)
    [Fact (Module.finrank ℝ E=n+2)] [IsFiniteMeasure ((volume : Measure E).toSphere)]
    (ctx : ActualLiteralNamedContext E (n+2) N) [IsFiniteMeasure ctx.measure]
    (hN : 0<N) (hq : 0<ctx.q) (hs : 0<ctx.s) (hsq : ctx.s≤ctx.q)
    (mProfile : ℕ→ℝ)
    (hModel : ∀ j,ctx.mass j=actualDyadicModelMass N mProfile j)
    (hProfile : ∀ j,ctx.profile j=actualDyadicCenteredProfile N (n+2) mProfile j)
    {Ψ : ℝ×(E×E)→ℝ} {U : Set (ℝ×(E×E))} (hU : IsOpen U) (hΨ : ContDiffOn ℝ ∞ Ψ U)
    (εA MB εB CB Ccap : ℝ) (hMB : 0≤MB) (hCB : 0≤CB) (hCcap : 0≤Ccap)
    (HB : ActualBRuleOnACollar n J Ψ εA MB εB CB Ccap)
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
    (η : E→ℝ) (hη : ContDiff ℝ ∞ η) (hηc : HasCompactSupport η)
    (Lchart : (ℝ×V)≃L[ℝ] E) (pole : E) (T : V→ₗᵢ[ℝ] E)
    (hpole : ‖pole‖=1) (ho : ∀ z,@inner ℝ E _ pole (T z)=0)
    (hLchart : ∀ t z,Lchart (t,z)=t • pole+T z)
    (hηsupp : tsupport η⊆{q | 0<(Lchart.symm q).1}) :
    ∃ Cmask≥(1:ℝ),∃ Camp≥(1:ℝ),∃ Cword≥(0:ℝ),
    let R := (2:ℝ)^N
    let σ := (ctx.s:ℝ)/N
    let Z := (2:ℝ)^ctx.s
    let Bdiam := Real.sqrt ((n+2:ℕ):ℝ)*ctx.cube.side
    ∀ (lossThreshold : ℕ) (err c aperture Aw Jtest Tloss Ttarget : ℝ),
    0≤err → 0<c → c≤1/2 → 0<aperture → aperture≤1 →
    1≤Aw → Ccap≤Aw → 3*Bdiam≤Aw → 0<Jtest →
    (((N+1)*((N+1)*2):ℕ):ℝ)*Cmask≤c*Z →
    4*c*(MB*Bdiam)*Jtest≤Z^450 → 16*MB*Bdiam*((n+1:ℕ)+1)≤Z^20 →
    2+MB*Bdiam≤Z^470 → (16/ctx.cube.side+3)^(n+2)≤Z →
    CB*(16/aperture+17)^(2*(n+2))≤R →
    ((2:ℝ)^mOrder*(2:ℝ)^mOrder)^2*(Cword*Cword)^2≤Z →
    ((4*Aw*(aperture⁻¹+5))^J)≤Z →
    ((3*(n+2)+1:ℕ):ℝ)+Tloss≤(26*σ)*(J:ℝ) → Ttarget+4*err+σ≤Tloss →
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
    ∀ (a₀ t₀ a v i : ℕ) (P Q : List (Fin (n+2)→Bool))
      (hlenP : P.length=a) (hlenQ:Q.length=a)
      (hwidth : a+100*ctx.q<v) (hv : v≤N) (ha₀ : a₀≤a) (hvt : v≤t₀) (hslack : t₀-v≤ctx.s)
      (hsplit : actualDescentSplit ctx.profile ctx.q N ctx.s a₀ t₀ a v≤a)
      (desc : MaskDescriptor) (hdesc : desc∈listedMaskDescriptors ctx.profile ctx.q N a₀ t₀)
      (had : a<desc.1) (hdv : desc.1≤v) (hL : desc.2.1=actualDescentActiveLength ctx.profile ctx.q N a₀ t₀ a)
      (hlevel : ((i+2:ℕ):ℝ)≤Jtest)
      (hPosP : 0<ctx.measure.real (SuffixParent ctx.basis ctx.origin ctx.cube P))
      (hPosQ : 0<ctx.measure.real (SuffixParent ctx.basis ctx.origin ctx.cube Q))
      (word₁ word₂ : List (Fin (Module.finrank ℝ V))) (hword₁ : word₁.length ≤ mOrder) (hword₂ : word₂.length ≤ mOrder)
      (Wnorm₁ Wnorm₂ amp₁ amp₂ : ℝ) (hWnorm₁ : 1≤Wnorm₁) (hWnorm₂ : 1≤Wnorm₂) (hamp₁:Camp≤amp₁) (hamp₂:Camp≤amp₂)
      (m₁ m₂ c₁ c₂ : E→ℂ) (hm₁ : Measurable m₁) (hm₂ : Measurable m₂) (hc₁ : Measurable c₁) (hc₂ : Measurable c₂)
      (hmB₁ : ∀ x,‖m₁ x‖≤1) (hmB₂ : ∀ x,‖m₂ x‖≤1)
      (hcB₁ : ∀ x,‖c₁ x‖≤amp₁⁻¹) (hcB₂ : ∀ x,‖c₂ x‖≤amp₂⁻¹),
      let Dscale := c⁻¹*directionTestScale R σ desc.2.1
      let s₀ := actualNamedActiveDescriptors ctx.profile ctx.q N a₀ t₀ a
      max 1 (s₀.card:ℝ)*Cmask*Dscale≤Wnorm₁ →
      max 1 (s₀.card:ℝ)*Cmask*Dscale≤Wnorm₂ →
      let u : ActualLiteralLiftedEndpoint E V := ⟨η,Lchart,pole,T,word₁,Wnorm₁,m₁,c₁⟩
      let w : ActualLiteralLiftedEndpoint E V := ⟨η,Lchart,pole,T,word₂,Wnorm₂,m₂,c₂⟩
      let p := desc.1
      (∀ (P' : bCanonicalParentPrefixes leaves a p P) (Q' : bCanonicalParentPrefixes leaves a p Q)
        (iu : Fin (endpointWordSplits word₁).length) (iw : Fin (endpointWordSplits word₂).length),
        shellNamedH ctx.measure ctx.measure (SuffixParent ctx.basis ctx.origin ctx.cube P'.val)
          (SuffixParent ctx.basis ctx.origin ctx.cube Q'.val) (ctx.mass p) (ctx.mass p) ctx.phase ctx.phase
          ((u.childWord iu).symbol ctx a₀ t₀ p i) ((w.childWord iw).symbol ctx a₀ t₀ p i)
          (n+2) ((2:ℝ)^p) ((2:ℝ)^v)≠∞) →
      ∃ P' Q' : List (Fin (n+2)→Bool),
        ∃ iu : Fin (endpointWordSplits word₁).length, ∃ iw : Fin (endpointWordSplits word₂).length,
        let child : ActualLiteralFullState E V (n+2) := .lifted a₀ t₀ p v i P' Q' (u.childWord iu) (w.childWord iw)
        child.valid ∧ P'.take a=P ∧ Q'.take a=Q ∧
          ActualNamedStep ctx.profile ctx.q ctx.s N
            (ActualLiteralFullState.frame (.lifted a₀ t₀ a v i P Q u w : ActualLiteralFullState E V (n+2))) child.frame .direct ∧
          ctx.fullEnergy (.lifted a₀ t₀ a v i P Q u w) ≤
            R^(-2*(ctx.profile p-ctx.profile a)+profileIntervalCost ctx.profile p a p+
              4*err+σ*((32*(n+2)+lossThreshold+3:ℕ):ℝ))*ctx.fullEnergy child+R^(-Ttarget) := by
  classical
  obtain ⟨Cmask,hCmask,Camp,hCamp,Cword,hCword,HD⟩ :=
    ActualBRuleOnACollar.direct_reached_persistent (E:=E) (H:=E)
      n J mOrder Ψ hU hΨ εA MB εB CB Ccap HB η hη hηc Lchart pole T hpole ho hLchart hηsupp
  refine ⟨Cmask,hCmask,Camp,hCamp,Cword,hCword,?_⟩
  dsimp only
  intro lossThreshold err c aperture Aw Jtest Tloss Ttarget herr hc hc₁ hap hap₁ hAw hcapAw hdiamAw hJtest hpayCount
    hsmall hpayGeom hpayWidth hpayTol hpayCap hpayWord hpayIBP hpayT hpayResidual hRadius hGood hLower hUpper
    a₀ t₀ a v i P Q hlenP hlenQ hwidth hv ha₀ hvt hslack hsplit desc hdesc had hdv hL hlevel hPosP hPosQ
    word₁ word₂ hword₁ hword₂ Wnorm₁ Wnorm₂ amp₁ amp₂ hWnorm₁ hWnorm₂ hamp₁ hamp₂
    m₁ m₂ c₁ c₂ hm₁ hm₂ hc₁M hc₂M hmB₁ hmB₂ hcB₁ hcB₂ hbudgetN₁ hbudgetN₂ hFinite
  let R := (2:ℝ)^N
  let σ := (ctx.s:ℝ)/N
  let Z := (2:ℝ)^ctx.s
  let Bdiam := Real.sqrt ((n+2:ℕ):ℝ)*ctx.cube.side
  let p := desc.1
  let L := desc.2.1
  let g := max a (p-L)
  let s₀ := actualNamedActiveDescriptors ctx.profile ctx.q N a₀ t₀ a
  let r := s₀.filter (fun D=>D.1≤p)
  let u : ActualLiteralLiftedEndpoint E V := ⟨η,Lchart,pole,T,word₁,Wnorm₁,m₁,c₁⟩
  let w : ActualLiteralLiftedEndpoint E V := ⟨η,Lchart,pole,T,word₂,Wnorm₂,m₂,c₂⟩
  have hR : 1≤R := one_le_pow₀ (by norm_num)
  have hRp : 0<R := zero_lt_one.trans_le hR
  have hσ : 0≤σ := by dsimp [σ]; positivity
  have hZpow : R^σ=Z := actualDyadicSlack_eq N ctx.s hN
  have hZ : 1≤Z := one_le_pow₀ (by norm_num)
  have hZ2 : 2≤Z := by dsimp [Z]; simpa using pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) (show 1≤ctx.s by omega)
  have hp : p≤N := hdv.trans hv
  have hap' : a≤p := had.le
  have hmarg := actual_direct_descriptor_B_data ctx.profile hq hsq hwidth hslack hvt hsplit desc hdesc had hdv hL
  obtain ⟨hL10,hvL,hag,hgp,hgslack,hX,hY,hLscale,hmem,hLmax⟩ := hmarg
  have hgs : g-a≤2*ctx.s := by dsimp [g,p,L] at *; omega
  have hLmax' : ∀ D∈s₀,D.2.1≤L := hLmax
  have hmem' : (p,p-g,false)∈s₀ := hmem
  have hdesc' (D:MaskDescriptor) (hD:D∈s₀) : D.1≤N := by
    obtain ⟨b,z,hb,hz,ho,_⟩ := (mem_listedMaskDescriptors_iff ctx.profile ctx.q N a₀ t₀ D).mp (Finset.mem_filter.mp hD).1
    have hh := descriptor_origin_span hq ho.1
    have huN := ho.1.2.1
    omega
  have hCountNat : s₀.card≤(N+1)*((N+1)*2) :=
    (Finset.card_le_card (Finset.filter_subset _ _)).trans (listedMaskDescriptors_card ctx.profile ctx.q N a₀ t₀)
  have hCountPay : max 1 (s₀.card:ℝ)*Cmask≤c*R^σ := by
    rw [hZpow]
    refine le_trans (mul_le_mul_of_nonneg_right (max_le ?_ (by exact_mod_cast hCountNat)) (zero_le_one.trans hCmask)) hpayCount
    exact_mod_cast (show 1≤(N+1)*((N+1)*2) by exact Nat.one_le_iff_ne_zero.mpr (by positivity))
  let Dscale := c⁻¹*directionTestScale R σ L
  have hBudget := actualDescriptor_symbol_budget ctx.tests s₀ L hR hσ hc hc₁ (zero_le_one.trans hCmask)
    hRadius hLmax' hCountPay
  obtain ⟨hDscale,hradius,hmask⟩ := hBudget
  let Xscale := (2:ℝ)^(v-p)
  let Yscale := (2:ℝ)^(p-a)
  let Lscale := (2:ℝ)^L
  let τ := Z^30/(2:ℝ)^p
  let δ := rejectionCapRadius Z Yscale aperture
  let W := Aw*(1+rejectionSymbolBudget Z Lscale+δ⁻¹+Yscale/Z^30)
  have hmask' : max 1 (s₀.card:ℝ)*Cmask*Dscale≤rejectionSymbolBudget Z Lscale := by
    simpa [Z,Lscale,Dscale,←hZpow] using hmask
  obtain ⟨hX',hY0,hY',hL0,hL',hFreqτ,hτ,hδ,hδ₁,hW,hWmask,hcapW,hsmall',hDr,hDa,hxyD,
    hwidth₁,hwidth₂,k,hk,hkCost⟩ :=
    actualB_dyadic_geometry_packet hR hσ ctx.s n a p v g g L (i+1) hZpow hag hag
      hgp.le hgp.le hdv hX hY hLscale ctx.cube.pos (Bdiam:=Bdiam) (mul_nonneg (Real.sqrt_nonneg _) ctx.cube.pos.le)
      hMB hc hap hap₁ hAw hCcap hcapAw hdiamAw hJtest hlevel hmask' hsmall hpayGeom hpayWidth
  let F : E≃ᵐ E := literalPhysicalNormalize e he.ne'
  let K := literalCanonicalClassSupport ctx.basis ctx.origin ctx.cube leaves
  let X := SuffixParent ctx.basis ctx.origin ctx.cube P∩K
  let Y := SuffixParent ctx.basis ctx.origin ctx.cube Q∩K
  have hF := literalPhysicalNormalize_exact (E:=E) e he.ne'
  have hX : MeasurableSet X := (suffixPhysicalCube_measurable ctx.basis ctx.origin _).inter
    (literalCanonicalClassSupport_measurable ctx.basis ctx.origin ctx.cube leaves)
  have hY : MeasurableSet Y := (suffixPhysicalCube_measurable ctx.basis ctx.origin _).inter
    (literalCanonicalClassSupport_measurable ctx.basis ctx.origin ctx.cube leaves)
  have hSX (x:E) (hx:x∈X) : F x∈closedBall (0:E) (1/10) := hXS x hx.2
  have hSY (x:E) (hx:x∈Y) : F x∈closedBall (0:E) (1/10) := hXS x hx.2
  have hPsrc (x:E) (hx:x∈X) : nearShellCoordinates ctx.basis ctx.origin (e • F x)∈ctx.cube.gridLeafUnion leaves ∧
      e • F x∈suffixPhysicalCube ctx.basis ctx.origin (ctx.cube.descend P) := by
    rw [hF]
    exact ⟨hx.2,hx.1⟩
  have hQsrc (x:E) (hx:x∈Y) : nearShellCoordinates ctx.basis ctx.origin (e • F x)∈ctx.cube.gridLeafUnion leaves ∧
      e • F x∈suffixPhysicalCube ctx.basis ctx.origin (ctx.cube.descend Q) := by
    rw [hF]
    exact ⟨hx.2,hx.1⟩
  have hXmeasure : ctx.measure.restrict X=ctx.measure.restrict (SuffixParent ctx.basis ctx.origin ctx.cube P) := by
    apply Measure.restrict_congr_set
    filter_upwards [hsuppLaw] with x hx
    change (x∈X)=(x∈SuffixParent ctx.basis ctx.origin ctx.cube P)
    simp [X,K,hx]
  have hYmeasure : ctx.measure.restrict Y=ctx.measure.restrict (SuffixParent ctx.basis ctx.origin ctx.cube Q) := by
    apply Measure.restrict_congr_set
    filter_upwards [hsuppLaw] with x hx
    change (x∈Y)=(x∈SuffixParent ctx.basis ctx.origin ctx.cube Q)
    simp [Y,K,hx]
  have hXmass : ctx.measure.real X=ctx.measure.real (SuffixParent ctx.basis ctx.origin ctx.cube P) := by
    rw [←measureReal_restrict_apply_univ,hXmeasure,measureReal_restrict_apply_univ]
  have hYmass : ctx.measure.real Y=ctx.measure.real (SuffixParent ctx.basis ctx.origin ctx.cube Q) := by
    rw [←measureReal_restrict_apply_univ,hYmeasure,measureReal_restrict_apply_univ]
  have hμ : 0<ctx.measure.real X := hXmass.symm ▸ hPosP
  have hν : 0<ctx.measure.real Y := hYmass.symm ▸ hPosQ
  have hPn := literalCanonical_parent_nonempty ctx.measure ctx.basis ctx.origin ctx.cube leaves a p hap' hp P hlenP hsuppLaw
    (by intro hzero; rw [Measure.real_def,hzero,ENNReal.toReal_zero] at hPosP; exact (lt_irrefl 0 hPosP))
  have hQn := literalCanonical_parent_nonempty ctx.measure ctx.basis ctx.origin ctx.cube leaves a p hap' hp Q hlenQ hsuppLaw
    (by intro hzero; rw [Measure.real_def,hzero,ENNReal.toReal_zero] at hPosQ; exact (lt_irrefl 0 hPosQ))
  obtain ⟨P',Q',iu,iw,hvalid,hmax⟩ := actualLiteralLiftedDirect_select ctx a₀ t₀ a p v i hdv P Q u w leaves hp hPn hQn
  let child : ActualLiteralFullState E V (n+2) := .lifted a₀ t₀ p v i P'.val Q'.val (u.childWord iu) (w.childWord iw)
  let Hchild := ctx.fullEnergy child
  have hH : 0≤Hchild := ctx.fullEnergy_nonneg _
  -- model packet, profile degree, cap loss and concrete parent-count
  -- bounds feed the actual direct_reached_persistent rule below.
  let I0 := mProfile p-mProfile a
  let Ainc := ctx.profile p-ctx.profile a
  let dstep := ((n+2:ℕ):ℝ)*((p:ℝ)-a)/N
  let childScale := (((2:ℝ)^v)/((2:ℝ)^p))^(n+2)
  obtain ⟨hmpos,_,hratio,hAinc,_,hScale,hcs,hScaleR⟩ :=
    actualB_model_scale_packet N (n+2) a p v hN hap' hdv hv mProfile mProfile
  have hM₁ : 0<ctx.mass a := by rw [hModel]; exact hmpos _
  have hm₁' : 0<ctx.mass p := by rw [hModel]; exact hmpos _
  have hRatio : (ctx.mass p*ctx.mass p)/(ctx.mass a*ctx.mass a)=R^(-I0)*R^(-I0) := by
    rw [hModel,hModel]; exact hratio
  have hAinc' : Ainc=I0-dstep/2 := by dsimp [Ainc]; rw [hProfile,hProfile]; exact hAinc
  have hCountP := literalCanonical_parent_count_profile ctx.measure ctx.basis ctx.origin ctx.cube leaves a p hp P mProfile err
    (fun j=>hLower p hp (bCanonicalParentEmbedding leaves a p P j)) (hUpper a (hap'.trans hp) P hlenP)
  have hCountQ := literalCanonical_parent_count_profile ctx.measure ctx.basis ctx.origin ctx.cube leaves a p hp Q mProfile err
    (fun j=>hLower p hp (bCanonicalParentEmbedding leaves a p Q j)) (hUpper a (hap'.trans hp) Q hlenQ)
  have hCount : (((bCanonicalParentPrefixes leaves a p P).card*(bCanonicalParentPrefixes leaves a p Q).card:ℕ):ℝ)≤R^(I0+I0+4*err) := by
    have H := bCanonical_occupied_pair_count hR _ _ hCountP hCountQ
    simpa [I0,show err+err+(err+err)=4*err by ring,show 2*err+2*err=4*err by ring] using H
  have hUpperP : ctx.measure.real X≤ctx.mass a*R^err := by
    rw [hXmass,hModel,actualDyadicModelMass,←Real.rpow_add hRp]
    have HH := hUpper a (hap'.trans hp) P hlenP
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top HH).trans_eq (ENNReal.toReal_ofReal (by positivity))
  have hUpperQ : ctx.measure.real Y≤ctx.mass a*R^err := by
    rw [hYmass,hModel,actualDyadicModelMass,←Real.rpow_add hRp]
    have HH := hUpper a (hap'.trans hp) Q hlenQ
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top HH).trans_eq (ENNReal.toReal_ofReal (by positivity))
  let Kmass := R^(2*err)
  have hKmass : 0≤Kmass := by dsimp [Kmass]; positivity
  have hKrat : ctx.measure.real X*ctx.measure.real Y/(ctx.mass a*ctx.mass a)≤Kmass := by
    simpa [Kmass,two_mul] using actualB_model_mass_loss hRp hM₁ hM₁ hμ.le hν.le hUpperP hUpperQ
  let bcost := profileIntervalCost ctx.profile p a p
  let lossD := σ*((32*(n+2)+lossThreshold+2:ℕ):ℝ)
  let threshold := actualParallelThreshold R σ lossThreshold (fun g p=>profileIntervalCost ctx.profile p g p) g p
  have hDegree : (((2^((n+2)*(g-a))*threshold)*(2*k+1)^(n+2):ℕ):ℝ)≤R^(bcost+lossD) := by
    have H := actualB_degree_profile_packet ctx.profile (n+2) ctx.s a g p lossThreshold k hR hσ hZpow hs
      hag hgp.le hgs ctx.cube.pos (by rwa [hZpow]) (by rwa [hZpow])
    simpa [bcost,lossD,threshold,show (2*(n+2)+30*(n+2)+lossThreshold+2:ℕ)=32*(n+2)+lossThreshold+2 by omega] using H
  have hYR : Yscale≤R := pow_le_pow_right₀ (by norm_num) (by omega)
  have hCapCost : CB*R^dstep*childScale*(16/δ+1)^(2*(n+2))≤R^((3*(n+2)+1:ℕ):ℝ) := by
    rw [show CB*R^dstep*childScale*(16/δ+1)^(2*(n+2))=CB*(R^dstep*childScale)*(16/δ+1)^(2*(n+2)) by ring]
    exact actualB_cap_residual_budget (n+2) hR hZ hY0 hYR hap hCB (by positivity) hScaleR hpayCap
  let mLeft := fun x:E=>(amp₁:ℂ)*star (c₁ x)*m₁ x
  let mRight := fun x:E=>(amp₂:ℂ)*star (c₂ x)*m₂ x
  have hamp₁0 : 0<amp₁ := zero_lt_one.trans_le (hCamp.trans hamp₁)
  have hamp₂0 : 0<amp₂ := zero_lt_one.trans_le (hCamp.trans hamp₂)
  have hmLeft : Measurable mLeft := (measurable_const.mul (Complex.continuous_conj.measurable.comp hc₁M)).mul hm₁
  have hmRight : Measurable mRight := (measurable_const.mul (Complex.continuous_conj.measurable.comp hc₂M)).mul hm₂
  have hmBLeft := bCanonicalCarrier_modulation_mul_bound m₁ c₁ hamp₁0 hmB₁ hcB₁
  have hmBRight := bCanonicalCarrier_modulation_mul_bound m₂ c₂ hamp₂0 hmB₂ hcB₂
  let f₁ := fun word s => bCanonicalCarrier ctx.tests N i s ctx.pole ctx.basis ctx.origin ctx.cube e F mLeft
    η Lchart pole T word Wnorm₁ (fun _=>(0:E)) 0 amp₁
  let f₂ := fun word s => bCanonicalCarrier ctx.tests N i s ctx.pole ctx.basis ctx.origin ctx.cube e F mRight
    η Lchart pole T word Wnorm₂ (fun _=>(0:E)) 0 amp₂
  have hRem : s₀\r=actualNamedActiveDescriptors ctx.profile ctx.q N a₀ t₀ p :=
    actualNamedActiveDescriptors_drop _ _ _ _ _ _ _ hap'
  have hf₁ : f₁ word₁ s₀=u.symbol ctx a₀ t₀ a i :=
    ActualLiteralLiftedEndpoint.symbol_carrier_eq ctx a₀ t₀ a i u e he.ne' hamp₁0
  have hf₂ : f₂ word₂ s₀=w.symbol ctx a₀ t₀ a i :=
    ActualLiteralLiftedEndpoint.symbol_carrier_eq ctx a₀ t₀ a i w e he.ne' hamp₂0
  have hfchild₁ (j:Fin (endpointWordSplits word₁).length) :
      f₁ ((endpointWordSplits word₁)[j]).2 (s₀\r)=(u.childWord j).symbol ctx a₀ t₀ p i := by
    rw [hRem]
    exact ActualLiteralLiftedEndpoint.symbol_carrier_eq ctx a₀ t₀ p i (u.childWord j) e he.ne' hamp₁0
  have hfchild₂ (j:Fin (endpointWordSplits word₂).length) :
      f₂ ((endpointWordSplits word₂)[j]).2 (s₀\r)=(w.childWord j).symbol ctx a₀ t₀ p i := by
    rw [hRem]
    exact ActualLiteralLiftedEndpoint.symbol_carrier_eq ctx a₀ t₀ p i (w.childWord j) e he.ne' hamp₂0
  let S := closedBall (0:E) (1/10)
  let P₀ := shellGraphNormalizedParent S F X
  let Q₀ := shellGraphNormalizedParent S F Y
  have hChild (P'':bCanonicalParentPrefixes leaves a p P) (Q'':bCanonicalParentPrefixes leaves a p Q)
      (ju:Fin (endpointWordSplits word₁).length) (jw:Fin (endpointWordSplits word₂).length) :
      shellNamedH ctx.measure ctx.measure
        (shellGraphOriginalChild S F X (bCanonicalCell ctx.basis ctx.origin ctx.cube e P₀ P''.val))
        (shellGraphOriginalChild S F Y (bCanonicalCell ctx.basis ctx.origin ctx.cube e Q₀ Q''.val))
        (ctx.mass p) (ctx.mass p) ctx.phase ctx.phase
        (f₁ ((endpointWordSplits word₁)[ju]).2 (s₀\r)) (f₂ ((endpointWordSplits word₂)[jw]).2 (s₀\r))
        (n+2) ((2:ℝ)^p) ((2:ℝ)^v)≤ENNReal.ofReal Hchild := by
    rw [show shellGraphOriginalChild S F X (bCanonicalCell ctx.basis ctx.origin ctx.cube e P₀ P''.val)=
        SuffixParent ctx.basis ctx.origin ctx.cube P''.val∩K from
        literalCanonical_original_child_eq F e hF ctx.basis ctx.origin ctx.cube leaves a p P hSX P'',
      show shellGraphOriginalChild S F Y (bCanonicalCell ctx.basis ctx.origin ctx.cube e Q₀ Q''.val)=
        SuffixParent ctx.basis ctx.origin ctx.cube Q''.val∩K from
        literalCanonical_original_child_eq F e hF ctx.basis ctx.origin ctx.cube leaves a p Q hSY Q'',
      hfchild₁,hfchild₂,←shellNamedH_original_class_inter ctx.measure ctx.measure _ _ K K hsuppLaw hsuppLaw]
    have hh := hmax P'' Q'' ju jw
    change (shellNamedH ctx.measure ctx.measure (SuffixParent ctx.basis ctx.origin ctx.cube P''.val)
      (SuffixParent ctx.basis ctx.origin ctx.cube Q''.val) (ctx.mass p) (ctx.mass p) ctx.phase ctx.phase
      ((u.childWord ju).symbol ctx a₀ t₀ p i) ((w.childWord jw).symbol ctx a₀ t₀ p i) (n+2)
      ((2:ℝ)^p) ((2:ℝ)^v)).toReal≤Hchild at hh
    exact (ENNReal.ofReal_toReal (hFinite P'' Q'' ju jw)).symm.trans_le (ENNReal.ofReal_le_ofReal hh)
  have HH := HD e he heA heB ctx.basis ctx.origin ctx.cube N a p g g (i+1)
    hag hag hgp.le hgp.le hp leaves leaves P Q hlenP hlenQ ctx.measure ctx.measure F F X Y hX hY hSX hSY
    hPsrc hQsrc (hPoints p hp) (hPoints p hp) ctx.phase ctx.phase hPhaseM hPhaseM
    (fun q x hx=>hPhase q x hx.2) (fun q x hx=>hPhase q x hx.2) hdom
    ctx.tests i s₀ s₀ r r ctx.pole ctx.pole mLeft mRight (fun _=>(0:E)) (fun _=>(0:E)) 0 0
    word₁ word₂ amp₁ amp₂ Wnorm₁ Wnorm₂ Dscale hmLeft hmRight hmBLeft hmBRight measurable_const measurable_const
    hamp₁ hamp₂ hDscale hWnorm₁ hWnorm₂ (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    (fun D hD=>(Finset.mem_filter.mp hD).2) (fun D hD=>(Finset.mem_filter.mp hD).2)
    hdesc' hdesc' hmem' hmem' hradius hradius hword₁ hword₂
    τ δ W ((2:ℝ)^v) R σ Xscale Yscale Lscale aperture Aw Jtest c threshold threshold k k
    hWmask hWmask hbudgetN₁ hbudgetN₂ (hGood i p g hp hgp.le) (hGood i p g hp hgp.le) hμ hν hτ hδ hδ₁ hW (by positivity)
    hR hσ hY0 hap hL0 hAw hJtest hc (by rw [hZpow]; exact hX') (by rw [hZpow]; exact hY') (by rw [hZpow]; exact hL') (by rw [hZpow]; exact hFreqτ) (by rw [hZpow])
    hcapW hsmall' hDr hDa hxyD hwidth₁ hwidth₂ hk hk
    (M₁:=ctx.mass a) (M₂:=ctx.mass a) (m₁:=ctx.mass p) (m₂:=ctx.mass p)
    (Pparent:=(2:ℝ)^a) (Pchild:=(2:ℝ)^p)
    hM₁ hM₁ hm₁' hm₁' (by positivity) (by positivity)
    (I₁:=I0) (I₂:=I0) (dstep:=dstep) (A₁:=Ainc) (A₂:=Ainc) (bcost₁:=bcost) (bcost₂:=bcost)
    (lossC:=4*err) (lossD:=lossD) (H:=Hchild) (childScale:=childScale) (K:=((3*(n+2)+1:ℕ):ℝ)) (Tloss:=Tloss)
    hH hcs hRatio hScale rfl Kmass hKmass hKrat hCount hDegree hDegree hAinc' hAinc' hCapCost hpayT hChild
  let charge := ((2:ℝ)^word₁.length*(2:ℝ)^word₂.length)^2*(Cword*Cword)^2
  have hcharge : charge≤R^σ := actualB_reached_charge_bound hR hCword mOrder _ _ hword₁ hword₂ (by rwa [hZpow])
  have hError : Kmass^2*((4*Aw*(aperture⁻¹+5))^J*R^(-Tloss))≤R^(-Ttarget) := by
    dsimp [Kmass]
    rw [←Real.rpow_mul_natCast hRp.le]
    calc
      _ ≤ R^(2*err*(2:ℕ))*(R^σ*R^(-Tloss)) := by
        gcongr
        rwa [hZpow]
      _ = R^(4*err+σ-Tloss) := by rw [←Real.rpow_add hRp,←Real.rpow_add hRp]; congr 1; push_cast; ring
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hR (by linarith only [hpayResidual])
  have hBound :
      shellNamedH ctx.measure ctx.measure X Y (ctx.mass a) (ctx.mass a) ctx.phase ctx.phase (f₁ word₁ s₀) (f₂ word₂ s₀)
        (n+2) ((2:ℝ)^a) ((2:ℝ)^v)≤
          ENNReal.ofReal (R^(-2*Ainc+bcost+4*err+lossD+σ)*Hchild+R^(-Ttarget)) := by
    refine HH.trans (ENNReal.ofReal_le_ofReal (add_le_add ?_ hError))
    rw [min_self,show -(Ainc+Ainc)= -2*Ainc by ring]
    calc
      _ ≤ R^(-2*Ainc+bcost+4*err+lossD)*(R^σ*Hchild) := by gcongr
      _ = _ := by rw [←mul_assoc,←Real.rpow_add hRp]
  have hParentBound := ENNReal.toReal_mono ENNReal.ofReal_ne_top hBound
  rw [ENNReal.toReal_ofReal (by positivity)] at hParentBound
  have hParentEq := shellNamedH_restrict_measure_eq ctx.measure ctx.measure X Y
    (SuffixParent ctx.basis ctx.origin ctx.cube P) (SuffixParent ctx.basis ctx.origin ctx.cube Q)
    hXmeasure hYmeasure (ctx.mass a) (ctx.mass a) ctx.phase ctx.phase (f₁ word₁ s₀) (f₂ word₂ s₀) (n+2) ((2:ℝ)^a) ((2:ℝ)^v)
  rw [hParentEq,hf₁,hf₂] at hParentBound
  refine ⟨P'.val,Q'.val,iu,iw,hvalid,bCanonicalParent_take leaves a p P P',
    bCanonicalParent_take leaves a p Q Q',ActualNamedStep.direct hwidth hv ha₀ hvt hslack hsplit hdesc had hdv hL,?_⟩
  change _≤R^(-2*Ainc+bcost+4*err+σ*((32*(n+2)+lossThreshold+3:ℕ):ℝ))*Hchild+R^(-Ttarget)
  convert hParentBound using 1
  dsimp [lossD]
  push_cast
  ring
end
end Falconer
