import Falconer.ActualLiteralHighBUniformChartsN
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
variable {E V : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E] [HasContDiffBump E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E]
  [MeasurableSpace (ShellPairSpace E)] [BorelSpace (ShellPairSpace E)]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] [SecondCountableTopology V] {N : ℕ}

/-- The concrete literal lifted direct frame: all original class
path, same-phase, model, mask, dyadic geometry and loss inputs
are named. The selected child is a true original path pair and
remaining inherited words, not a separately assigned H. -/
theorem actualLiteral_high_B_family_uniformN (n J mOrder : ℕ)
    [Fact (Module.finrank ℝ E=n+2)] [IsFiniteMeasure ((volume : Measure E).toSphere)]
    {Ψ : ℝ×(E×E)→ℝ} {U : Set (ℝ×(E×E))} (hU : IsOpen U) (hΨ : ContDiffOn ℝ ∞ Ψ U)
    (εA MB εB CB Ccap : ℝ) (hMB : 0≤MB) (hCB : 0≤CB) (hCcap : 0≤Ccap)
    (HB : ActualBRuleOnACollar n J Ψ εA MB εB CB Ccap)
    (Ncap : ℕ) (η : Fin Ncap→E→ℝ) (hη : ∀ k,ContDiff ℝ ∞ (η k)) (hηc : ∀ k,HasCompactSupport (η k))
    (Lchart : Fin Ncap→(ℝ×V)≃L[ℝ] E) (pole : Fin Ncap→E) (T : Fin Ncap→V→ₗᵢ[ℝ] E)
    (hpole : ∀ k,‖pole k‖=1) (ho : ∀ k z,@inner ℝ E _ (pole k) (T k z)=0)
    (hLchart : ∀ k t z,Lchart k (t,z)=t • pole k+T k z)
    (hηsupp : ∀ k,tsupport (η k)⊆{q | 0<((Lchart k).symm q).1})
    (S : Fin Ncap→ℕ→Finset (ZoomInverseWord V)) (Jinv : ℕ)
    (hWords : ∀ tag : ShellWordTag S Jinv,
      ((endpointWordSplits tag.2.2.1.1.toList)[tag.2.2.2]).1.length ≤ mOrder ∧
      ((endpointWordSplits tag.2.2.1.1.toList)[tag.2.2.2]).2.length ≤ mOrder) :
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
    ∀ (a t p v i : ℕ) (P Q : List (Fin (n+2)→Bool))
      (hlenP : P.length=a) (hlenQ:Q.length=a)
      (htN:t≤N) (hwidth:a+100*ctx.q<t) (hp:IsSelectedRepresentative ctx.profile ctx.q N a t p)
      (hhalf:2*p≤a+t) (hpv:p≤v) (hvt:v≤t) (hnear:t-v<ctx.s)
      (hlevel : ((i+2:ℕ):ℝ)≤Jtest)
      (hPosP : 0<ctx.measure.real (SuffixParent ctx.basis ctx.origin ctx.cube P))
      (hPosQ : 0<ctx.measure.real (SuffixParent ctx.basis ctx.origin ctx.cube Q))
      (F G : E≃ᵐ E) (W amp₁ amp₂ : ℝ) (hW : 1≤W) (hamp₁ : Camp≤amp₁) (hamp₂ : Camp≤amp₂),
      let L := actualDescentActiveLength ctx.profile ctx.q N a t a
      let Dscale := c⁻¹*directionTestScale R σ L
      let s₀ := actualNamedActiveDescriptors ctx.profile ctx.q N a t a
      max 1 (s₀.card:ℝ)*Cmask*Dscale≤W →
      ∀ z : ShellWordTag S Jinv×ShellPairSpace E,
        let k := z.1.1
        let word := (endpointWordSplits z.1.2.2.1.1.toList)[z.1.2.2.2]
        let u := actualLiteralHighLiftEndpoint ctx F (η k) (Lchart k) (pole k) (T k) word.1 W amp₁ shellEmbedLeft z.2
        let w := actualLiteralHighLiftEndpoint ctx G (η k) (Lchart k) (pole k) (T k) word.2 W amp₂ shellEmbedRight (-z.2)
        Nonempty (ActualLiteralHighBOutput ctx a t p v i P Q u w
          (R^(-2*(ctx.profile p-ctx.profile a)+profileIntervalCost ctx.profile p a p+
              4*err+σ*((32*(n+2)+lossThreshold+3:ℕ):ℝ))) (R^(-Ttarget))) := by
  classical
  obtain ⟨Cmask,hCmask,Camp,hCamp,Cword,hCword,HD⟩ :=
    actualLiteral_high_B_uniform_chartsN (E:=E) (V:=V) n J mOrder hU hΨ εA MB εB CB Ccap hMB hCB hCcap HB Ncap η hη hηc Lchart pole T hpole ho hLchart hηsupp
  refine ⟨Cmask,hCmask,Camp,hCamp,Cword,hCword,?_⟩
  intro N ctx inst hN hq hs hsq mProfile hModel hProfile e he heA heB leaves hsuppLaw hXS hPoints hdom hPhaseM hPhase
  dsimp only
  intro lossThreshold err c aperture Aw Jtest Tloss Ttarget herr hc hc₁ hap hap₁ hAw hcapAw hdiamAw hJtest hpayCount
    hsmall hpayGeom hpayWidth hpayTol hpayCap hpayWord hpayIBP hpayT hpayResidual hRadius hGood hLower hUpper
    a t p v i P Q hlenP hlenQ htN hwidth hp hhalf hpv hvt hnear hlevel hPosP hPosQ F G W amp₁ amp₂ hW hamp₁ hamp₂ hbudget z
  let k := z.1.1
  let word := (endpointWordSplits z.1.2.2.1.1.toList)[z.1.2.2.2]
  let u := actualLiteralHighLiftEndpoint ctx F (η k) (Lchart k) (pole k) (T k) word.1 W amp₁ shellEmbedLeft z.2
  let w := actualLiteralHighLiftEndpoint ctx G (η k) (Lchart k) (pole k) (T k) word.2 W amp₂ shellEmbedRight (-z.2)
  have hamp₁' : 0<amp₁ := zero_lt_one.trans_le (hCamp.trans hamp₁)
  have hamp₂' : 0<amp₂ := zero_lt_one.trans_le (hCamp.trans hamp₂)
  have hcu : Measurable u.modulation :=
    actualLiteralHighLiftEndpoint_modulation_measurable ctx F (η k) (Lchart k) (pole k) (T k)
      word.1 W amp₁ shellEmbedLeft shellEmbedLeft_smooth.continuous.measurable z.2
  have hcw : Measurable w.modulation :=
    actualLiteralHighLiftEndpoint_modulation_measurable ctx G (η k) (Lchart k) (pole k) (T k)
      word.2 W amp₂ shellEmbedRight shellEmbedRight_smooth.continuous.measurable (-z.2)
  have hbu : ∀ x,‖u.modulation x‖≤amp₁⁻¹ :=
    actualLiteralHighLiftEndpoint_modulation_bound ctx F (η k) (Lchart k) (pole k) (T k)
      word.1 W amp₁ hamp₁' shellEmbedLeft z.2
  have hbw : ∀ x,‖w.modulation x‖≤amp₂⁻¹ :=
    actualLiteralHighLiftEndpoint_modulation_bound ctx G (η k) (Lchart k) (pole k) (T k)
      word.2 W amp₂ hamp₂' shellEmbedRight (-z.2)
  exact HD ctx hN hq hs hsq mProfile hModel hProfile e he heA heB leaves hsuppLaw hXS hPoints hdom hPhaseM hPhase k lossThreshold err c aperture Aw Jtest Tloss Ttarget herr hc hc₁ hap hap₁ hAw hcapAw hdiamAw hJtest hpayCount
    hsmall hpayGeom hpayWidth hpayTol hpayCap hpayWord hpayIBP hpayT hpayResidual hRadius hGood hLower hUpper
    a t p v i P Q hlenP hlenQ htN hwidth hp hhalf hpv hvt hnear hlevel hPosP hPosQ
    word.1 word.2 (hWords z.1).1 (hWords z.1).2 W W amp₁ amp₂ hW hW hamp₁ hamp₂
    ctx.rootSpatial ctx.rootSpatial u.modulation w.modulation ctx.rootSpatial_measurable ctx.rootSpatial_measurable
    hcu hcw ctx.rootSpatial_bound ctx.rootSpatial_bound hbu hbw hbudget hbudget
end
end Falconer
