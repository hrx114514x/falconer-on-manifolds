import Falconer.ActualLiteralDirectUniformChartsN
import Falconer.ActualLiteralPairAdmissible
import Falconer.ActualLiteralHFinite
import Falconer.ActualLiteralNamedFullBudget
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
theorem actualLiteral_direct_admissible_frame_uniformN (n J mOrder : ℕ)
    [Fact (Module.finrank ℝ E=n+2)] [IsFiniteMeasure ((volume : Measure E).toSphere)]
    {Ψ : ℝ×(E×E)→ℝ} {U : Set (ℝ×(E×E))} (hU : IsOpen U) (hΨ : ContDiffOn ℝ ∞ Ψ U)
    (εA MB εB CB Ccap : ℝ) (hMB : 0≤MB) (hCB : 0≤CB) (hCcap : 0≤Ccap)
    (HB : ActualBRuleOnACollar n J Ψ εA MB εB CB Ccap)
    (Ncap : ℕ) (η : Fin Ncap→E→ℝ) (hη : ∀ k,ContDiff ℝ ∞ (η k)) (hηc : ∀ k,HasCompactSupport (η k))
    (Lchart : Fin Ncap→(ℝ×V)≃L[ℝ] E) (pole : Fin Ncap→E) (T : Fin Ncap→V→ₗᵢ[ℝ] E)
    (hpole : ∀ k,‖pole k‖=1) (ho : ∀ k z,@inner ℝ E _ (pole k) (T k z)=0)
    (hLchart : ∀ k t z,Lchart k (t,z)=t • pole k+T k z)
    (hηsupp : ∀ k,tsupport (η k)⊆{q | 0<((Lchart k).symm q).1}) :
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
      (globalMask globalAmp : ℝ) (hglobalMask : Cmask≤globalMask) (hglobalAmp : Camp≤globalAmp)
      (u w : ActualLiteralLiftedEndpoint E V),
      ActualLiteralPairAdmissible ctx a₀ t₀ a globalMask globalAmp c mOrder η Lchart pole T u w →
      let p := desc.1
      ∃ P' Q' : List (Fin (n+2)→Bool),
        ∃ iu : Fin (endpointWordSplits u.word).length, ∃ iw : Fin (endpointWordSplits w.word).length,
        let child : ActualLiteralFullState E V (n+2) := .lifted a₀ t₀ p v i P' Q' (u.childWord iu) (w.childWord iw)
        child.valid ∧ P'.take a=P ∧ Q'.take a=Q ∧
          ActualLiteralPairAdmissible ctx a₀ t₀ p globalMask globalAmp c mOrder η Lchart pole T
            (u.childWord iu) (w.childWord iw) ∧
          (∀ x (q:DirectionSphere E),‖(u.childWord iu).symbol ctx a₀ t₀ p i (x,q)‖≤1) ∧
          (∀ x (q:DirectionSphere E),‖(w.childWord iw).symbol ctx a₀ t₀ p i (x,q)‖≤1) ∧
          ActualNamedStep ctx.profile ctx.q ctx.s N
            (ActualLiteralFullState.frame (.lifted a₀ t₀ a v i P Q u w : ActualLiteralFullState E V (n+2))) child.frame .direct ∧
          ctx.fullEnergy (.lifted a₀ t₀ a v i P Q u w) ≤
            R^(-2*(ctx.profile p-ctx.profile a)+profileIntervalCost ctx.profile p a p+
              4*err+σ*((32*(n+2)+lossThreshold+3:ℕ):ℝ))*ctx.fullEnergy child+R^(-Ttarget) := by
  classical
  obtain ⟨Cmask,hCmask,Camp,hCamp,Cword,hCword,HD⟩ :=
    actualLiteral_direct_uniform_chartsN (E:=E) (V:=V) n J mOrder hU hΨ εA MB εB CB Ccap hMB hCB hCcap HB Ncap η hη hηc Lchart pole T hpole ho hLchart hηsupp
  refine ⟨Cmask,hCmask,Camp,hCamp,Cword,hCword,?_⟩
  intro N ctx inst hN hq hs hsq mProfile hModel hProfile e he heA heB leaves hsuppLaw hXS hPoints hdom hPhaseM hPhase
  dsimp only
  intro lossThreshold err c aperture Aw Jtest Tloss Ttarget herr hc hc₁ hap hap₁ hAw hcapAw hdiamAw hJtest hpayCount
    hsmall hpayGeom hpayWidth hpayTol hpayCap hpayWord hpayIBP hpayT hpayResidual hRadius hGood hLower hUpper
    a₀ t₀ a v i P Q hlenP hlenQ hwidth hv ha₀ hvt hslack hsplit desc hdesc had hdv hLdesc hlevel hPosP hPosQ
    globalMask globalAmp hglobalMask hglobalAmp u w hAdm
  obtain ⟨⟨k,huch,hwch⟩,hU,hW⟩ := hAdm
  rcases u with ⟨ηu,Lu,pu,Tu,wu,Wu,mu,cu⟩
  rcases w with ⟨ηw,Lw,pw,Tw,ww,Ww,mw,cw⟩
  rcases huch with ⟨rfl,rfl,rfl,rfl⟩
  rcases hwch with ⟨rfl,rfl,rfl,rfl⟩
  let u : ActualLiteralLiftedEndpoint E V := ⟨η k,Lchart k,pole k,T k,wu,Wu,mu,cu⟩
  let w : ActualLiteralLiftedEndpoint E V := ⟨η k,Lchart k,pole k,T k,ww,Ww,mw,cw⟩
  have hU' := hU.weaken hc hglobalMask hglobalAmp (zero_lt_one.trans_le hCamp)
  have hW' := hW.weaken hc hglobalMask hglobalAmp (zero_lt_one.trans_le hCamp)
  have hB₁ := hU'.mask_budget
  have hB₂ := hW'.mask_budget
  rw [←hLdesc] at hB₁ hB₂
  have H := HD ctx hN hq hs hsq mProfile hModel hProfile e he heA heB leaves hsuppLaw hXS hPoints hdom hPhaseM hPhase k lossThreshold err c aperture Aw Jtest Tloss Ttarget herr hc hc₁ hap hap₁ hAw hcapAw hdiamAw hJtest hpayCount
    hsmall hpayGeom hpayWidth hpayTol hpayCap hpayWord hpayIBP hpayT hpayResidual hRadius hGood hLower hUpper
    a₀ t₀ a v i P Q hlenP hlenQ hwidth hv ha₀ hvt hslack hsplit desc hdesc had hdv hLdesc hlevel hPosP hPosQ
    u.word w.word hU'.word_length hW'.word_length u.scale w.scale Camp Camp hU'.scale_one hW'.scale_one le_rfl le_rfl
    u.spatial w.spatial u.modulation w.modulation hU'.spatialM hW'.spatialM hU'.modulationM hW'.modulationM
    hU'.spatial_bound hW'.spatial_bound hU'.modulation_bound hW'.modulation_bound hB₁ hB₂
  obtain ⟨P',Q',iu,iw,hvalid,hP,hQ,hbu,hbw,hstep,hpay⟩ := H
  have hAdm' : ActualLiteralPairAdmissible ctx a₀ t₀ a globalMask globalAmp c mOrder η Lchart pole T u w :=
    ⟨⟨k,⟨rfl,rfl,rfl,rfl⟩,⟨rfl,rfl,rfl,rfl⟩⟩,hU,hW⟩
  exact ⟨P',Q',iu,iw,hvalid,hP,hQ,hAdm'.childWords had.le
    (zero_le_one.trans (hCmask.trans hglobalMask)) hc iu iw,hbu,hbw,hstep,hpay⟩
end
end Falconer
