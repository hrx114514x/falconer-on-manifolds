import Falconer.ActualLiteralNamedFullHighA
import Falconer.ActualLiteralPairAdmissible
import Falconer.ActualHighAChargeOuter
import Falconer.ActualLiteralNamedFullHighSelect
import Falconer.ActualIntrinsicNamedABRules
import Falconer.ActualLowNamedNormalizedABridge

open Set MeasureTheory Metric Filter ChartedSpace
open scoped ContDiff InnerProductSpace BigOperators ENNReal Topology Manifold
namespace Falconer
noncomputable section
open Classical
set_option maxHeartbeats 1000000
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [FiniteDimensional ℝ E] [HasContDiffBump E] [MeasurableSpace E] [BorelSpace E]
  [HasContDiffBump (FixedFrameMorseParameter E)]
  [MeasurableSpace (ShellPairSpace E)] [BorelSpace (ShellPairSpace E)] [Nontrivial E]

/-- Apply the actual intrinsic high A rule to a genuine original
positive state and the exact normalized original measures. Its
entire family of named H premises comes from actual B outputs,
then a single actual lifted child is chosen even over continuous
Fourier parameters. The remaining hypotheses are the concrete
high A numerical/geometry budgets and actual B local evidence. -/
theorem actualLiteralNamedHigh_A_paid
    (n j Ndepth Ncap : ℕ)
    (ctx : ActualLiteralNamedContext E (n+1) Ndepth) [IsFiniteMeasure ctx.measure]
    [IsFiniteMeasure ((volume : Measure E).toSphere)]
    (ε d₀ Cinv Cgeom : ℝ)
    (e : Fin Ncap→E) (T : Fin Ncap→EuclideanSpace ℝ (Fin n)→ₗᵢ[ℝ] E)
    (S : Fin Ncap→ℕ→Finset (ZoomInverseWord (EuclideanSpace ℝ (Fin n))))
    (η : Fin Ncap→E→ℝ) (L : Fin Ncap→(ℝ×EuclideanSpace ℝ (Fin n))≃L[ℝ] E)
    (Md : ℝ) (w₀ : FixedFrameMorseParameter E→E) (Φ : ℝ→E×E→ℝ)
    (D : FixedFrameMorseParameter E→ℝ)
    (Ptest : Set (ℝ×ℝ×E×E)) (K : Set (FixedFrameSegment E)) (Rloc : ℝ)
    (hA : ActualNamedAHighRule n j ε d₀ Cinv Cgeom Ncap e T S η L Md w₀ Φ D Ptest K Rloc)
    [Nonempty (ShellWordTag S (j+1))]
    (hη : ∀ i,ContDiff ℝ ∞ (η i)) (hηc : ∀ i,HasCompactSupport (η i))
    (hsupp : ∀ i,tsupport (η i)⊆{q | 0<((L i).symm q).1})
    (κ : ℝ×ℝ×E×E) (hκ : κ∈Ptest) (hκ₁ : 0<κ.1) (hκε : κ.1≤ε/2) (hκ₂ : 0<κ.2.1)
    (hgeom : ∀ u∈closedBall (0:E) Rloc, ∀ v∈closedBall (0:E) Rloc, (shellCellFrame κ (u,v)).2∈K)
    (a t p v i : ℕ) (hq : 0<ctx.q) (hwidth : a+100*ctx.q<t) (ht : t≤Ndepth)
    (hp : IsSelectedRepresentative ctx.profile ctx.q Ndepth a t p) (hhalf : 2*p≤a+t)
    (hpv : p≤v) (hvt : v≤t) (hnear : t-v<ctx.s)
    (hscale : (κ.1*κ.2.1)⁻¹=(2:ℝ)^a)
    (hΦeq : ctx.phase=Φ κ.1) (hΦ : Measurable ctx.phase)
    (P Q : List (Fin (n+1)→Bool)) (hM : 0<ctx.mass a) (hMp : 0<ctx.mass p)
    (W q δ Kpow Loss TA Camp Cmask c Bexp TB Ttarget : ℝ) (mOrder : ℕ)
    (hW : 1≤W) (hq₀ : 0≤q) (hq₁ : q≤1)
    (hqδ : q≤((2:ℝ)^Ndepth)^(-δ))
    (hsmall : W^2/(((2:ℝ)^v/2)*(κ.1*κ.2.1)*d₀)≤q)
    (hpow : Kpow+(Loss+TA)/2≤δ*(j+1:ℕ)) (hWpow : W^(n+2)≤((2:ℝ)^Ndepth)^Kpow)
    (hCamp : 0<Camp) (hCmask : 0≤Cmask) (hc : 0<c)
    (hWords : ∀ tag : ShellWordTag S (j+1),
      ((endpointWordSplits tag.2.2.1.1.toList)[tag.2.2.2]).1.length ≤ mOrder ∧
      ((endpointWordSplits tag.2.2.1.1.toList)[tag.2.2.2]).2.length ≤ mOrder)
    (hMask : max 1 ((actualNamedActiveDescriptors ctx.profile ctx.q Ndepth a t a).card:ℝ)*Cmask*
      (c⁻¹*directionTestScale ((2:ℝ)^Ndepth) ((ctx.s:ℝ)/Ndepth)
        (actualDescentActiveLength ctx.profile ctx.q Ndepth a t a))≤W) :
    let R := (2:ℝ)^Ndepth
    let σ := (ctx.s:ℝ)/Ndepth
    let KB := R^Bexp
    let EB := R^(-TB)
    let Cres := ((Cinv*d₀^(-(n:ℝ)/2))*((2:ℝ)^(4*(j+1)+(n+1))))^2
    (2≤R^σ) → (Ttarget+2*σ≤TA) → (Ttarget+2*σ≤TB) →
    2*(actualHighALeadingCharge n (Fintype.card (ShellWordTag S (j+1)))
      (separationMeasure (V:=ShellPairSpace E) univ) (ENNReal.ofReal Cgeom)
      (shellGnomonicEnergyCost (Module.finrank ℝ E) Md) (ENNReal.ofReal (Camp*Camp))).toReal≤R^σ →
    2*Cres≤R^σ →
    let F := actualLowPhysicalLeftCoord κ hκ₁.ne' hκ₂.ne'
    let G := actualLowPhysicalRightCoord κ hκ₁.ne' hκ₂.ne'
    let X := SuffixParent ctx.basis ctx.origin ctx.cube P
    let Y := SuffixParent ctx.basis ctx.origin ctx.cube Q
    let ρ := ctx.measure.map F.symm
    let ν := ctx.measure.map G.symm
    let X' := F.symm '' X
    let Y' := G.symm '' Y
    let μ₁ := shellModelMeasure ρ X' (ctx.mass a)
    let μ₂ := shellModelMeasure ν Y' (ctx.mass a)
    let a₁ := fun z : E×E=>(actualLowPhysicalEndpointMask Ndepth ctx.basis ctx.origin ctx.cube ctx.profile ctx.q a t i ctx.tests ctx.pole (F z.1,z.2):ℂ)
    let a₂ := fun z : E×E=>(actualLowPhysicalEndpointMask Ndepth ctx.basis ctx.origin ctx.cube ctx.profile ctx.q a t i ctx.tests ctx.pole (G z.1,z.2):ℂ)
    let u₁ := fun z : ShellWordTag S (j+1)×ShellPairSpace E=>
      let k := z.1.1
      let word := (endpointWordSplits z.1.2.2.1.1.toList)[z.1.2.2.2]
      actualLiteralHighLiftEndpoint ctx F (η k) (L k) (e k) (T k) word.1 W Camp shellEmbedLeft z.2
    let u₂ := fun z : ShellWordTag S (j+1)×ShellPairSpace E=>
      let k := z.1.1
      let word := (endpointWordSplits z.1.2.2.1.1.toList)[z.1.2.2.2]
      actualLiteralHighLiftEndpoint ctx G (η k) (L k) (e k) (T k) word.2 W Camp shellEmbedRight (-z.2)
    ∀ (hμ₁ : ∀ᵐ u ∂μ₁,u∈closedBall (0:E) Rloc)
      (hμ₂ : ∀ᵐ w ∂μ₂,w∈closedBall (0:E) Rloc)
      (hLoss : (κ.1*κ.2.1)*(volume.restrict (Icc ((2:ℝ)^v/2) (2*(2:ℝ)^v))).real univ*
        ((μ₁.real univ)*(μ₂.real univ))^2≤R^Loss)
      (hjet₁ : ∀ x w,‖w‖=1→∀ k≤4*(j+1)+(n+1),‖iteratedFDeriv ℝ k (fun z=>a₁ (x,z)) w‖≤W^k)
      (hjet₂ : ∀ x w,‖w‖=1→∀ k≤4*(j+1)+(n+1),‖iteratedFDeriv ℝ k (fun z=>a₂ (x,z)) w‖≤W^k)
      (hB : ∀ z,Nonempty (ActualLiteralHighBOutput ctx a t p v i P Q (u₁ z) (u₂ z) KB EB)),
      ∃ P' Q' : List (Fin (n+1)→Bool), ∃ u w : ActualLiteralLiftedEndpoint E (EuclideanSpace ℝ (Fin n)),
        P'.length=p ∧ Q'.length=p ∧ P'.take a=P ∧ Q'.take a=Q ∧
        ActualLiteralPairAdmissible ctx a t p Cmask Camp c mOrder η L e T u w ∧
        ENNReal.ofReal (((2:ℝ)^a)⁻¹)*(∫⁻ r in Icc ((2:ℝ)^v/2) (2*(2:ℝ)^v),
           ‖shellPhysicalTargetAggregate μ₁ μ₂ (fun x=>D (shellCellFrame κ x))
             (fun x : E×E=>a₁ (x.1,w₀ (shellCellFrame κ x))*star (a₂ (x.2,w₀ (shellCellFrame κ x)))) n ((2:ℝ)^a) r‖ₑ^2) ≤
        ENNReal.ofReal (R^(Bexp+σ)*ctx.fullEnergy (.lifted a t p v i P' Q' u w)+R^(-Ttarget)) := by
  dsimp only
  intro hZ hTA hTB hLead hRes hμ₁ hμ₂ hLoss hjet₁ hjet₂ hB
  let R := (2:ℝ)^Ndepth
  let σ := (ctx.s:ℝ)/Ndepth
  let KB := R^Bexp
  let EB := R^(-TB)
  let F := actualLowPhysicalLeftCoord κ hκ₁.ne' hκ₂.ne'
  let G := actualLowPhysicalRightCoord κ hκ₁.ne' hκ₂.ne'
  let X := SuffixParent ctx.basis ctx.origin ctx.cube P
  let Y := SuffixParent ctx.basis ctx.origin ctx.cube Q
  let μ₁ := shellModelMeasure (ctx.measure.map F.symm) (F.symm '' X) (ctx.mass a)
  let μ₂ := shellModelMeasure (ctx.measure.map G.symm) (G.symm '' Y) (ctx.mass a)
  let a₁ := fun z : E×E=>(actualLowPhysicalEndpointMask Ndepth ctx.basis ctx.origin ctx.cube ctx.profile
    ctx.q a t i ctx.tests ctx.pole (F z.1,z.2):ℂ)
  let a₂ := fun z : E×E=>(actualLowPhysicalEndpointMask Ndepth ctx.basis ctx.origin ctx.cube ctx.profile
    ctx.q a t i ctx.tests ctx.pole (G z.1,z.2):ℂ)
  have hR : 1≤R := one_le_pow₀ (by norm_num)
  have hσ : 0≤σ := by dsimp [σ]; positivity
  obtain ⟨z,out,hvalid,hstep,hphysical⟩ :=
    actualLiteralNamedHigh_A_selected n j Ndepth Ncap ctx ε d₀ Cinv Cgeom e T S η L Md w₀ Φ D Ptest K Rloc hA
      hη hηc hsupp κ hκ hκ₁ hκε hκ₂ hgeom a t p v i hq hwidth ht hp hhalf hpv hvt hnear hscale hΦeq hΦ
      P Q hM hMp W 1 1 R q δ Kpow Loss TA Camp Camp KB EB hW (by norm_num) (by norm_num) hR
      hq₀ hq₁ hqδ hsmall hpow hWpow hCamp hCamp (by positivity) hμ₁ hμ₂ hLoss
      (by simpa only [one_mul] using hjet₁) (by simpa only [one_mul] using hjet₂) hB
  let Cres := ((Cinv*d₀^(-(n:ℝ)/2))*((2:ℝ)^(4*(j+1)+(n+1))))^2
  let Fenergy := ENNReal.ofReal ((2:ℝ)^a)⁻¹*(∫⁻ r in Icc ((2:ℝ)^v/2) (2*(2:ℝ)^v),
      ‖shellPhysicalTargetAggregate μ₁ μ₂ (fun x=>D (shellCellFrame κ x))
        (fun x : E×E=>a₁ (x.1,w₀ (shellCellFrame κ x))*star (a₂ (x.2,w₀ (shellCellFrame κ x))))
        n ((2:ℝ)^a) r‖ₑ^2)
  have hPhys : Fenergy ≤ 2*(ENNReal.ofReal ((2:ℝ)^n)*
      (2*((Fintype.card (ShellWordTag S (j+1)):ℝ≥0∞)^2*((separationMeasure (V:=ShellPairSpace E) univ)^2*
        ((ENNReal.ofReal Cgeom)^2*((shellGnomonicEnergyCost (Module.finrank ℝ E) Md)^2*
          ((ENNReal.ofReal (Camp*Camp))^2*ENNReal.ofReal (R^Bexp*(2*ctx.fullEnergy out.child)+R^(-TB))))))))+
      ENNReal.ofReal (Cres*R^(-TA))) := by
    change Fenergy ≤ _ at hphysical
    simpa only [KB,EB,Cres,mul_one] using hphysical
  have hResult := actualHigh_AB_selected_loss_outer n (Fintype.card (ShellWordTag S (j+1)))
    (separationMeasure (V:=ShellPairSpace E) univ) (ENNReal.ofReal Cgeom)
    (shellGnomonicEnergyCost (Module.finrank ℝ E) Md) (ENNReal.ofReal (Camp*Camp))
    (measure_ne_top _ _) ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
    (Bexp:=Bexp) (F:=Fenergy)
    hR hσ hZ (ctx.fullEnergy_nonneg out.child) (sq_nonneg _) hLead hRes hTA hTB hPhys
  let k := z.1.1
  let word := (endpointWordSplits z.1.2.2.1.1.toList)[z.1.2.2.2]
  let u := actualLiteralHighLiftEndpoint ctx F (η k) (L k) (e k) (T k) word.1 W Camp shellEmbedLeft z.2
  let w := actualLiteralHighLiftEndpoint ctx G (η k) (L k) (e k) (T k) word.2 W Camp shellEmbedRight (-z.2)
  have hModU : Measurable u.modulation :=
    actualLiteralHighLiftEndpoint_modulation_measurable ctx F (η k) (L k) (e k) (T k)
      word.1 W Camp shellEmbedLeft shellEmbedLeft_smooth.continuous.measurable z.2
  have hModW : Measurable w.modulation :=
    actualLiteralHighLiftEndpoint_modulation_measurable ctx G (η k) (L k) (e k) (T k)
      word.2 W Camp shellEmbedRight shellEmbedRight_smooth.continuous.measurable (-z.2)
  have hModBU : ∀ x, ‖u.modulation x‖≤Camp⁻¹ :=
    actualLiteralHighLiftEndpoint_modulation_bound ctx F (η k) (L k) (e k) (T k)
      word.1 W Camp hCamp shellEmbedLeft z.2
  have hModBW : ∀ x, ‖w.modulation x‖≤Camp⁻¹ :=
    actualLiteralHighLiftEndpoint_modulation_bound ctx G (η k) (L k) (e k) (T k)
      word.2 W Camp hCamp shellEmbedRight (-z.2)
  have hPair : ActualLiteralPairAdmissible ctx a t a Cmask Camp c mOrder η L e T u w :=
    ⟨⟨k,⟨rfl,rfl,rfl,rfl⟩,⟨rfl,rfl,rfl,rfl⟩⟩,
      ⟨hW,hMask,(hWords z.1).1,ctx.rootSpatial_measurable,hModU,ctx.rootSpatial_bound,hModBU⟩,
      ⟨hW,hMask,(hWords z.1).2,ctx.rootSpatial_measurable,hModW,ctx.rootSpatial_bound,hModBW⟩⟩
  have hap : a≤p := by
    have hh := selecting_inner_margins hq hp.1
    omega
  refine ⟨out.left,out.right,u.childWord out.leftWord,w.childWord out.rightWord,out.left_len,out.right_len,
    out.left_prefix,out.right_prefix,hPair.childWords hap hCmask hc out.leftWord out.rightWord,?_⟩
  change Fenergy≤ENNReal.ofReal (R^(Bexp+σ)*ctx.fullEnergy
    (.lifted a t p v i out.left out.right (u.childWord out.leftWord) (w.childWord out.rightWord))+R^(-Ttarget))
  change Fenergy≤ENNReal.ofReal (R^(Bexp+σ)*ctx.fullEnergy
    (.lifted a t p v i out.left out.right (u.childWord out.leftWord) (w.childWord out.rightWord))+R^(-Ttarget)) at hResult
  exact hResult
end
end Falconer
