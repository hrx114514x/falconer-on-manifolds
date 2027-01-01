import Falconer.ActualLiteralGenericBFrameUniformN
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
theorem actualLiteral_direct_lifted_frame_uniform (n J mOrder : ℕ)
    [Fact (Module.finrank ℝ E=n+2)] [IsFiniteMeasure ((volume : Measure E).toSphere)]
    {Ψ : ℝ×(E×E)→ℝ} {U : Set (ℝ×(E×E))} (hU : IsOpen U) (hΨ : ContDiffOn ℝ ∞ Ψ U)
    (εA MB εB CB Ccap : ℝ) (hMB : 0≤MB) (hCB : 0≤CB) (hCcap : 0≤Ccap)
    (HB : ActualBRuleOnACollar n J Ψ εA MB εB CB Ccap)
    (η : E→ℝ) (hη : ContDiff ℝ ∞ η) (hηc : HasCompactSupport η)
    (Lchart : (ℝ×V)≃L[ℝ] E) (pole : E) (T : V→ₗᵢ[ℝ] E)
    (hpole : ‖pole‖=1) (ho : ∀ z,@inner ℝ E _ pole (T z)=0)
    (hLchart : ∀ t z,Lchart (t,z)=t • pole+T z)
    (hηsupp : tsupport η⊆{q | 0<(Lchart.symm q).1}) :
    ∃ Cmask≥(1:ℝ),∃ Camp≥(1:ℝ),∃ Cword≥(0:ℝ),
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
    actualLiteral_B_lifted_frame_uniform (E:=E) (V:=V) n J mOrder hU hΨ εA MB εB CB Ccap hMB hCB hCcap HB
      η hη hηc Lchart pole T hpole ho hLchart hηsupp
  refine ⟨Cmask,hCmask,Camp,hCamp,Cword,hCword,?_⟩
  intro N ctx inst hN hq hs hsq mProfile hModel hProfile e he heA heB leaves hsuppLaw hXS hPoints hdom hPhaseM hPhase
  dsimp only
  intro lossThreshold err c aperture Aw Jtest Tloss Ttarget herr hc hc₁ hap hap₁ hAw hcapAw hdiamAw hJtest hpayCount
    hsmall hpayGeom hpayWidth hpayTol hpayCap hpayWord hpayIBP hpayT hpayResidual hRadius hGood hLower hUpper
    a₀ t₀ a v i P Q hlenP hlenQ hwidth hv ha₀ hvt hslack hsplit desc hdesc had hdv hLdesc hlevel hPosP hPosQ
    word₁ word₂ hword₁ hword₂ Wnorm₁ Wnorm₂ amp₁ amp₂ hWnorm₁ hWnorm₂ hamp₁ hamp₂
    m₁ m₂ c₁ c₂ hm₁ hm₂ hc₁M hc₂M hmB₁ hmB₂ hcB₁ hcB₂ hbudgetN₁ hbudgetN₂ hFinite
  obtain ⟨hL10,hvL,hag,hgp,hgslack,hX,hY,hLscale,hmem,hLmax⟩ :=
    actual_direct_descriptor_B_data ctx.profile hq hsq hwidth hslack hvt hsplit desc hdesc had hdv hLdesc
  let p := desc.1
  let L := desc.2.1
  let g := max a (p-L)
  have hgs : g-a≤2*ctx.s := by dsimp [g,p,L] at *; omega
  obtain ⟨P',Q',iu,iw,hvalid,hP,hQ,hB⟩ :=
    HD ctx hN hq hs hsq mProfile hModel hProfile e he heA heB leaves hsuppLaw hXS hPoints hdom hPhaseM hPhase lossThreshold err c aperture Aw Jtest Tloss Ttarget herr hc hc₁ hap hap₁ hAw hcapAw hdiamAw hJtest hpayCount
      hsmall hpayGeom hpayWidth hpayTol hpayCap hpayWord hpayIBP hpayT hpayResidual hRadius hGood hLower hUpper
      a₀ t₀ a v i P Q hlenP hlenQ hv p g L hag hgp hgs hdv hX hY hLscale hmem hLmax
      hlevel hPosP hPosQ word₁ word₂ hword₁ hword₂ Wnorm₁ Wnorm₂ amp₁ amp₂ hWnorm₁ hWnorm₂ hamp₁ hamp₂
      m₁ m₂ c₁ c₂ hm₁ hm₂ hc₁M hc₂M hmB₁ hmB₂ hcB₁ hcB₂ hbudgetN₁ hbudgetN₂ hFinite
  exact ⟨P',Q',iu,iw,hvalid,hP,hQ,ActualNamedStep.direct hwidth hv ha₀ hvt hslack hsplit hdesc had hdv hLdesc,hB⟩
end
end Falconer
