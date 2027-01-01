import Falconer.ActualLiteralRawEndpointBudget
import Falconer.ActualLiteralNamedFullCoeff
import Falconer.ActualLiteralHFinite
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
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E] [HasContDiffBump E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E]
  {N : ℕ}

/-- The concrete literal lifted direct frame: all original class
path, same-phase, model, mask, dyadic geometry and loss inputs
are named. The selected child is a true original path pair and
remaining inherited words, not a separately assigned H. -/
theorem actualLiteral_raw_direct_frame_uniform (n J : ℕ)
    [Fact (Module.finrank ℝ E=n+2)] [IsFiniteMeasure ((volume : Measure E).toSphere)]
    {Ψ : ℝ×(E×E)→ℝ} {U : Set (ℝ×(E×E))} (hU : IsOpen U) (hΨ : ContDiffOn ℝ ∞ Ψ U)
    (εA MB εB CB Ccap : ℝ) (hMB : 0≤MB) (hCB : 0≤CB) (hCcap : 0≤Ccap)
    (HB : ActualBRuleOnACollar n J Ψ εA MB εB CB Ccap)
    :
    ∃ Cmask≥(1:ℝ),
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
    ,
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
      (m₁ m₂ : E→ℂ) (hm₁:Measurable m₁) (hm₂:Measurable m₂) (hmB₁:∀ x,‖m₁ x‖≤1) (hmB₂:∀ x,‖m₂ x‖≤1),
      let p := desc.1
      ∃ P' Q' : List (Fin (n+2)→Bool),
        let child : ActualLiteralFullState E (EuclideanSpace ℝ (Fin (n+1))) (n+2) := .raw (.angular a₀ t₀ p v i P' Q' m₁ m₂)
        child.valid ∧ P'.take a=P ∧ Q'.take a=Q ∧
          ActualNamedStep ctx.profile ctx.q ctx.s N
            (ActualLiteralFullState.frame (.raw (.angular a₀ t₀ a v i P Q m₁ m₂) : ActualLiteralFullState E (EuclideanSpace ℝ (Fin (n+1))) (n+2))) child.frame .direct ∧
          ctx.fullEnergy (.raw (.angular a₀ t₀ a v i P Q m₁ m₂) : ActualLiteralFullState E (EuclideanSpace ℝ (Fin (n+1))) (n+2)) ≤
            R^(-2*(ctx.profile p-ctx.profile a)+profileIntervalCost ctx.profile p a p+
              4*err+σ*((32*(n+2)+lossThreshold+2:ℕ):ℝ))*ctx.fullEnergy child+R^(-Ttarget) := by
  classical
  haveI : Fact (Module.finrank ℝ E=(n+1)+1) := ⟨by simpa [Nat.add_assoc] using (Fact.out : Module.finrank ℝ E=n+2)⟩
  obtain ⟨Cmask,hCmask,HR⟩ := actualLiteralRaw_endpoint_budget_uniformN (E:=E) (d:=n+2) (n+1) J
  refine ⟨Cmask,hCmask,?_⟩
  intro N ctx inst hN hq hs hsq mProfile hModel hProfile e he heA heB leaves hsuppLaw hXS hPoints hdom hPhaseM hPhase
  dsimp only
  intro lossThreshold err c aperture Aw Jtest Tloss Ttarget herr hc hc₁ hap hap₁ hAw hcapAw hdiamAw hJtest hpayCount
    hsmall hpayGeom hpayWidth hpayTol hpayCap hpayIBP hpayT hpayResidual hRadius hGood hLower hUpper
    a₀ t₀ a v i P Q hlenP hlenQ hwidth hv ha₀ hvt hslack hsplit desc hdesc had hdv hLdesc hlevel hPosP hPosQ
    m₁ m₂ hm₁ hm₂ hmB₁ hmB₂
  let R := (2:ℝ)^N
  let σ := (ctx.s:ℝ)/N
  let Z := (2:ℝ)^ctx.s
  let Bdiam := Real.sqrt ((n+2:ℕ):ℝ)*ctx.cube.side
  let s₀ := actualNamedActiveDescriptors ctx.profile ctx.q N a₀ t₀ a
  let p := desc.1
  let L := desc.2.1
  let g := max a (p-L)
  obtain ⟨hL10,hvL,hag,hgp,hgslack,hX,hY,hLscale,hmem,hLmax⟩ :=
    actual_direct_descriptor_B_data ctx.profile hq hsq hwidth hslack hvt hsplit desc hdesc had hdv hLdesc
  have hgs : g-a≤2*ctx.s := by dsimp [g,p,L] at *; omega
  have hR : 1≤R := one_le_pow₀ (by norm_num)
  have hRp : 0<R := zero_lt_one.trans_le hR
  have hσ : 0≤σ := by dsimp [σ]; positivity
  have hZpow : R^σ=Z := actualDyadicSlack_eq N ctx.s hN
  have hZ : 1≤Z := one_le_pow₀ (by norm_num)
  have hZ2 : 2≤Z := by dsimp [Z]; simpa using pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) (show 1≤ctx.s by omega)
  have hp : p≤N := hdv.trans hv
  have hap' : a≤p := hag.trans hgp.le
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
  let I := (bCanonicalParentPrefixes leaves a p P)×(bCanonicalParentPrefixes leaves a p Q)
  let energy (z:I) := ctx.fullEnergy (.raw (.angular a₀ t₀ p v i z.1.val z.2.val m₁ m₂)
    : ActualLiteralFullState E (EuclideanSpace ℝ (Fin (n+1))) (n+2))
  have hne : (Finset.univ : Finset I).Nonempty := by
    obtain ⟨P',hP'⟩ := hPn
    obtain ⟨Q',hQ'⟩ := hQn
    exact ⟨(⟨P',hP'⟩,⟨Q',hQ'⟩),Finset.mem_univ _⟩
  obtain ⟨z,_,hmax⟩ := (Finset.univ : Finset I).exists_max_image energy hne
  let Hchild := energy z
  have hH : 0≤Hchild := ctx.fullEnergy_nonneg _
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
  let f₁ := ctx.angularSymbol a₀ t₀ a i m₁
  let f₂ := ctx.angularSymbol a₀ t₀ a i m₂
  have Hraw₁ := HR ctx a₀ t₀ a i m₁ hm₁ hmB₁ Dscale W hDscale hradius hWmask
  have Hraw₂ := HR ctx a₀ t₀ a i m₂ hm₂ hmB₂ Dscale W hDscale hradius hWmask
  have hsub := actualNamedActiveDescriptors_antitone ctx.profile ctx.q N a₀ t₀ a p hap'
  have hcard : ((actualNamedActiveDescriptors ctx.profile ctx.q N a₀ t₀ p).card:ℝ)≤s₀.card :=
    by exact_mod_cast Finset.card_le_card hsub
  have hmaskChild : max 1 ((actualNamedActiveDescriptors ctx.profile ctx.q N a₀ t₀ p).card:ℝ)*Cmask*Dscale≤W :=
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (max_le_max le_rfl hcard) (zero_le_one.trans hCmask))
      (zero_le_one.trans hDscale)).trans hWmask
  have Hbchild₁ := HR ctx a₀ t₀ p i m₁ hm₁ hmB₁ Dscale W hDscale (fun D hD=>hradius D (hsub hD)) hmaskChild
  have Hbchild₂ := HR ctx a₀ t₀ p i m₂ hm₂ hmB₂ Dscale W hDscale (fun D hD=>hradius D (hsub hD)) hmaskChild
  let S := closedBall (0:E) (1/10)
  let P₀ := shellGraphNormalizedParent S F X
  let Q₀ := shellGraphNormalizedParent S F Y
  have hChild (P'':bCanonicalParentPrefixes leaves a p P) (Q'':bCanonicalParentPrefixes leaves a p Q) :
      shellNamedH ctx.measure ctx.measure
        (shellGraphOriginalChild S F X (bCanonicalCell ctx.basis ctx.origin ctx.cube e P₀ P''.val))
        (shellGraphOriginalChild S F Y (bCanonicalCell ctx.basis ctx.origin ctx.cube e Q₀ Q''.val))
        (ctx.mass p) (ctx.mass p) ctx.phase ctx.phase f₁ f₂
        (n+2) ((2:ℝ)^p) ((2:ℝ)^v)≤ENNReal.ofReal Hchild := by
    rw [show shellGraphOriginalChild S F X (bCanonicalCell ctx.basis ctx.origin ctx.cube e P₀ P''.val)=
        SuffixParent ctx.basis ctx.origin ctx.cube P''.val∩K from
        literalCanonical_original_child_eq F e hF ctx.basis ctx.origin ctx.cube leaves a p P hSX P'',
      show shellGraphOriginalChild S F Y (bCanonicalCell ctx.basis ctx.origin ctx.cube e Q₀ Q''.val)=
        SuffixParent ctx.basis ctx.origin ctx.cube Q''.val∩K from
        literalCanonical_original_child_eq F e hF ctx.basis ctx.origin ctx.cube leaves a p Q hSY Q'',
      ←shellNamedH_original_class_inter ctx.measure ctx.measure _ _ K K hsuppLaw hsuppLaw]
    have hdrop := ctx.angularEnergy_reached a₀ t₀ a p v i hap' hp P''.val Q''.val
      (bCanonicalParent_length leaves a p hp P P'') (bCanonicalParent_length leaves a p hp Q Q'') m₁ m₂
    have hfin := shellNamedH_finite_of_sphereBound ctx.measure ctx.measure
      (SuffixParent ctx.basis ctx.origin ctx.cube P''.val) (SuffixParent ctx.basis ctx.origin ctx.cube Q''.val)
      hm₁' hm₁' ctx.phase ctx.phase (ctx.angularSymbol a₀ t₀ p i m₁) (ctx.angularSymbol a₀ t₀ p i m₂)
      Hbchild₁.2.2.1 Hbchild₂.2.2.1 (n+2) (P:=(2:ℝ)^p) (R:=(2:ℝ)^v) (by positivity) (by positivity)
    refine hdrop.trans ?_
    change ctx.angularEnergy a₀ t₀ p v i P''.val Q''.val m₁ m₂≤ENNReal.ofReal Hchild
    rw [←ENNReal.ofReal_toReal (show ctx.angularEnergy a₀ t₀ p v i P''.val Q''.val m₁ m₂≠∞ from hfin)]
    exact ENNReal.ofReal_le_ofReal (hmax (P'',Q'') (Finset.mem_univ _))
  have hTest₁ (P':bCanonicalParentPrefixes leaves a p P) (q:DirectionSphere E) (x:S)
      (hx:x∈bCanonicalCell ctx.basis ctx.origin ctx.cube e P₀ P'.val) (hnz:f₁ (F.symm x,q)≠0) :
      q∈retainedPhysicalParallelGood Finset.univ Ψ e
        (fun j:bCanonicalOccupiedPrefixes leaves p=>e⁻¹ • suffixPhysicalCentre ctx.basis ctx.origin (ctx.cube.descend j.val))
        (bCanonicalParentEmbedding leaves a p P P') (Bdiam/(2:ℝ)^g) (directionTestWidth R σ Jtest (i+1:ℕ) p)
        (threshold:ℝ≥0∞) := by
    apply hGood i p g hp hgp.le (bCanonicalParentEmbedding leaves a p P P')
    have hphys : F.symm (x:E)=e • (x:E) := by rw [←hF (F.symm (x:E)),F.apply_symm_apply]
    refine actualLiteralRaw_original_test ctx a₀ t₀ a i p g hp hmem' P'.val (bCanonicalParent_length leaves a p hp P P')
      (F.symm x) ?_ m₁ q hnz
    rw [hphys]
    exact hx.2
  have hTest₂ (Q':bCanonicalParentPrefixes leaves a p Q) (q:DirectionSphere E) (x:S)
      (hx:x∈bCanonicalCell ctx.basis ctx.origin ctx.cube e Q₀ Q'.val) (hnz:f₂ (F.symm x,q)≠0) :
      q∈retainedPhysicalParallelGood Finset.univ Ψ e
        (fun j:bCanonicalOccupiedPrefixes leaves p=>e⁻¹ • suffixPhysicalCentre ctx.basis ctx.origin (ctx.cube.descend j.val))
        (bCanonicalParentEmbedding leaves a p Q Q') (Bdiam/(2:ℝ)^g) (directionTestWidth R σ Jtest (i+1:ℕ) p)
        (threshold:ℝ≥0∞) := by
    apply hGood i p g hp hgp.le (bCanonicalParentEmbedding leaves a p Q Q')
    have hphys : F.symm (x:E)=e • (x:E) := by rw [←hF (F.symm (x:E)),F.apply_symm_apply]
    refine actualLiteralRaw_original_test ctx a₀ t₀ a i p g hp hmem' Q'.val (bCanonicalParent_length leaves a p hp Q Q')
      (F.symm x) ?_ m₂ q hnz
    rw [hphys]
    exact hx.2
  have HH := HB e he heA heB ctx.basis ctx.origin ctx.cube N a p g g (i+1)
    hag hag hgp.le hgp.le hp leaves leaves P Q hlenP hlenQ ctx.measure ctx.measure F F X Y hX hY hSX hSY
    hPsrc hQsrc (hPoints p hp) (hPoints p hp) ctx.phase ctx.phase f₁ f₂ hPhaseM hPhaseM Hraw₁.1 Hraw₂.1
    (fun q x hx=>hPhase q x hx.2) (fun q x hx=>hPhase q x hx.2)
    Hraw₁.2.1 Hraw₂.2.1 Hraw₁.2.2.1 Hraw₂.2.2.1
    τ δ W ((2:ℝ)^v) R σ Xscale Yscale Lscale aperture Aw Jtest c threshold threshold k k
    hTest₁ hTest₂ hμ hν hτ hδ hδ₁ hW (by positivity)
    hR hσ hY0 hap hL0 hAw hJtest hc (by rw [hZpow]; exact hX') (by rw [hZpow]; exact hY') (by rw [hZpow]; exact hL')
    (by rw [hZpow]; exact hFreqτ) (by rw [hZpow]) hcapW hsmall' hDr hDa hxyD hwidth₁ hwidth₂ hk hk Hraw₁.2.2.2 Hraw₂.2.2.2
    (M₁:=ctx.mass a) (M₂:=ctx.mass a) (m₁:=ctx.mass p) (m₂:=ctx.mass p)
    (Pparent:=(2:ℝ)^a) (Pchild:=(2:ℝ)^p)
    hM₁ hM₁ hm₁' hm₁' (by positivity) (by positivity)
    (I₁:=I0) (I₂:=I0) (dstep:=dstep) (A₁:=Ainc) (A₂:=Ainc) (bcost₁:=bcost) (bcost₂:=bcost)
    (lossC:=4*err) (lossD:=lossD) (H:=Hchild) (childScale:=childScale) (K:=((3*(n+2)+1:ℕ):ℝ)) (Tloss:=Tloss)
    hH hcs hRatio hScale rfl Kmass hKmass hKrat hCount hDegree hDegree hAinc' hAinc' hCapCost hpayT hChild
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
      shellNamedH ctx.measure ctx.measure X Y (ctx.mass a) (ctx.mass a) ctx.phase ctx.phase f₁ f₂
        (n+2) ((2:ℝ)^a) ((2:ℝ)^v)≤
          ENNReal.ofReal (R^(-2*Ainc+bcost+4*err+lossD)*Hchild+R^(-Ttarget)) := by
    refine HH.trans (ENNReal.ofReal_le_ofReal (add_le_add ?_ hError))
    rw [min_self,show -(Ainc+Ainc)= -2*Ainc by ring]
  have hParentBound := ENNReal.toReal_mono ENNReal.ofReal_ne_top hBound
  rw [ENNReal.toReal_ofReal (by positivity)] at hParentBound
  have hParentEq := shellNamedH_restrict_measure_eq ctx.measure ctx.measure X Y
    (SuffixParent ctx.basis ctx.origin ctx.cube P) (SuffixParent ctx.basis ctx.origin ctx.cube Q)
    hXmeasure hYmeasure (ctx.mass a) (ctx.mass a) ctx.phase ctx.phase f₁ f₂ (n+2) ((2:ℝ)^a) ((2:ℝ)^v)
  rw [hParentEq] at hParentBound
  refine ⟨z.1.val,z.2.val,⟨bCanonicalParent_length leaves a p hp P z.1,
    bCanonicalParent_length leaves a p hp Q z.2,hdv⟩,bCanonicalParent_take leaves a p P z.1,
    bCanonicalParent_take leaves a p Q z.2,ActualNamedStep.direct hwidth hv ha₀ hvt hslack hsplit hdesc had hdv hLdesc,?_⟩
  exact hParentBound
end
end Falconer
