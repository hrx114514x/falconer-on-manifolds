import Falconer.ActualLiteralDirectOutputUniformN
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
theorem actualLiteral_direct_uniform_chartsN (n J mOrder : ℕ)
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
    ∀ k : Fin Ncap, ∀ (lossThreshold : ℕ) (err c aperture Aw Jtest Tloss Ttarget : ℝ),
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
      let u : ActualLiteralLiftedEndpoint E V := ⟨η k,Lchart k,pole k,T k,word₁,Wnorm₁,m₁,c₁⟩
      let w : ActualLiteralLiftedEndpoint E V := ⟨η k,Lchart k,pole k,T k,word₂,Wnorm₂,m₂,c₂⟩
      let p := desc.1
      ∃ P' Q' : List (Fin (n+2)→Bool),
        ∃ iu : Fin (endpointWordSplits word₁).length, ∃ iw : Fin (endpointWordSplits word₂).length,
        let child : ActualLiteralFullState E V (n+2) := .lifted a₀ t₀ p v i P' Q' (u.childWord iu) (w.childWord iw)
        child.valid ∧ P'.take a=P ∧ Q'.take a=Q ∧
          (∀ x (q:DirectionSphere E),‖(u.childWord iu).symbol ctx a₀ t₀ p i (x,q)‖≤1) ∧
          (∀ x (q:DirectionSphere E),‖(w.childWord iw).symbol ctx a₀ t₀ p i (x,q)‖≤1) ∧
          ActualNamedStep ctx.profile ctx.q ctx.s N
            (ActualLiteralFullState.frame (.lifted a₀ t₀ a v i P Q u w : ActualLiteralFullState E V (n+2))) child.frame .direct ∧
          ctx.fullEnergy (.lifted a₀ t₀ a v i P Q u w) ≤
            R^(-2*(ctx.profile p-ctx.profile a)+profileIntervalCost ctx.profile p a p+
              4*err+σ*((32*(n+2)+lossThreshold+3:ℕ):ℝ))*ctx.fullEnergy child+R^(-Ttarget) := by
  classical
  have HH (k:Fin Ncap) := actualLiteral_direct_lifted_output_uniform (E:=E) (V:=V) n J mOrder hU hΨ εA MB εB CB Ccap hMB hCB hCcap HB (η k) (hη k) (hηc k) (Lchart k) (pole k) (T k)
    (hpole k) (ho k) (hLchart k) (hηsupp k)
  choose Cmask hCmask Camp hCamp Cword hCword HD using HH
  let CM := 1+∑ k:Fin Ncap,Cmask k
  let CA := 1+∑ k:Fin Ncap,Camp k
  let CW := 1+∑ k:Fin Ncap,Cword k
  have hCM1 : 1≤CM := le_add_of_nonneg_right (Finset.sum_nonneg (fun k _=>zero_le_one.trans (hCmask k)))
  have hCA1 : 1≤CA := le_add_of_nonneg_right (Finset.sum_nonneg (fun k _=>zero_le_one.trans (hCamp k)))
  have hCW1 : 0≤CW := zero_le_one.trans (le_add_of_nonneg_right (Finset.sum_nonneg (fun k _=>hCword k)))
  have hCM (k:Fin Ncap) : Cmask k≤CM :=
    (Finset.single_le_sum (fun i _=>zero_le_one.trans (hCmask i)) (Finset.mem_univ k)).trans (le_add_of_nonneg_left (by norm_num))
  have hCA (k:Fin Ncap) : Camp k≤CA :=
    (Finset.single_le_sum (fun i _=>zero_le_one.trans (hCamp i)) (Finset.mem_univ k)).trans (le_add_of_nonneg_left (by norm_num))
  have hCW (k:Fin Ncap) : Cword k≤CW :=
    (Finset.single_le_sum (fun i _=>hCword i) (Finset.mem_univ k)).trans (le_add_of_nonneg_left (by norm_num))
  refine ⟨CM,hCM1,CA,hCA1,CW,hCW1,?_⟩
  intro N ctx inst hN hq hs hsq mProfile hModel hProfile e he heA heB leaves hsuppLaw hXS hPoints hdom hPhaseM hPhase
  dsimp only
  intro k lossThreshold err c aperture Aw Jtest Tloss Ttarget herr hc hc₁ hap hap₁ hAw hcapAw hdiamAw hJtest hpayCount
    hsmall hpayGeom hpayWidth hpayTol hpayCap hpayWord hpayIBP hpayT hpayResidual hRadius hGood hLower hUpper
    a₀ t₀ a v i P Q hlenP hlenQ hwidth hv ha₀ hvt hslack hsplit desc hdesc had hdv hLdesc hlevel hPosP hPosQ
    word₁ word₂ hword₁ hword₂ Wnorm₁ Wnorm₂ amp₁ amp₂ hWnorm₁ hWnorm₂ hamp₁ hamp₂
    m₁ m₂ c₁ c₂ hm₁ hm₂ hc₁M hc₂M hmB₁ hmB₂ hcB₁ hcB₂ hbudgetN₁ hbudgetN₂
  let R := (2:ℝ)^N
  let σ := (ctx.s:ℝ)/N
  let s₀ := actualNamedActiveDescriptors ctx.profile ctx.q N a₀ t₀ a
  let L := desc.2.1
  let Dscale := c⁻¹*directionTestScale R σ L
  have hDscale : 0≤Dscale := mul_nonneg (inv_nonneg.mpr hc.le) (directionTestScale_pos R σ L).le
  have hpayCount' : (((N+1)*((N+1)*2):ℕ):ℝ)*Cmask k≤c*((2:ℝ)^ctx.s) :=
    (mul_le_mul_of_nonneg_left (hCM k) (by positivity)).trans hpayCount
  have hpayWord' : ((2:ℝ)^mOrder*(2:ℝ)^mOrder)^2*(Cword k*Cword k)^2≤(2:ℝ)^ctx.s := by
    refine le_trans ?_ hpayWord
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀
      (mul_nonneg (hCword k) (hCword k)) (mul_le_mul (hCW k) (hCW k) (hCword k) hCW1) 2) (by positivity)
  have hbud₁ : max 1 (s₀.card:ℝ)*Cmask k*Dscale≤Wnorm₁ :=
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hCM k) (by positivity)) hDscale).trans hbudgetN₁
  have hbud₂ : max 1 (s₀.card:ℝ)*Cmask k*Dscale≤Wnorm₂ :=
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hCM k) (by positivity)) hDscale).trans hbudgetN₂
  exact HD k ctx hN hq hs hsq mProfile hModel hProfile e he heA heB leaves hsuppLaw hXS hPoints hdom hPhaseM hPhase lossThreshold err c aperture Aw Jtest Tloss Ttarget herr hc hc₁ hap hap₁ hAw hcapAw hdiamAw hJtest hpayCount'
    hsmall hpayGeom hpayWidth hpayTol hpayCap hpayWord' hpayIBP hpayT hpayResidual hRadius hGood hLower hUpper
    a₀ t₀ a v i P Q hlenP hlenQ hwidth hv ha₀ hvt hslack hsplit desc hdesc had hdv hLdesc hlevel hPosP hPosQ word₁ word₂ hword₁ hword₂
    Wnorm₁ Wnorm₂ amp₁ amp₂ hWnorm₁ hWnorm₂ ((hCA k).trans hamp₁) ((hCA k).trans hamp₂)
    m₁ m₂ c₁ c₂ hm₁ hm₂ hc₁M hc₂M hmB₁ hmB₂ hcB₁ hcB₂ hbud₁ hbud₂
end
end Falconer
