import Falconer.ActualLiteralNamedFullHighTransport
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
  [MeasurableSpace (ShellPairSpace E)] [BorelSpace (ShellPairSpace E)]

/-- Apply the actual intrinsic high A rule to a genuine original
positive state and the exact normalized original measures. Its
entire family of named H premises comes from actual B outputs,
then a single actual lifted child is chosen even over continuous
Fourier parameters. The remaining hypotheses are the concrete
high A numerical/geometry budgets and actual B local evidence. -/
theorem actualLiteralNamedHigh_A_selected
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
    (W Aamp Bamp Qscale q δ Kpow Loss Tloss Amp₁ Amp₂ KB EB : ℝ)
    (hW : 1≤W) (hAamp : 0≤Aamp) (hBamp : 0≤Bamp) (hQ : 1≤Qscale) (hq₀ : 0≤q) (hq₁ : q≤1)
    (hqδ : q≤Qscale^(-δ))
    (hsmall : W^2/(((2:ℝ)^v/2)*(κ.1*κ.2.1)*d₀)≤q)
    (hpow : Kpow+(Loss+Tloss)/2≤δ*(j+1:ℕ)) (hWpow : W^(n+2)≤Qscale^Kpow)
    (hAmp₁ : 0<Amp₁) (hAmp₂ : 0<Amp₂) (hKB : 0≤KB) :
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
      actualLiteralHighLiftEndpoint ctx F (η k) (L k) (e k) (T k) word.1 W Amp₁ shellEmbedLeft z.2
    let u₂ := fun z : ShellWordTag S (j+1)×ShellPairSpace E=>
      let k := z.1.1
      let word := (endpointWordSplits z.1.2.2.1.1.toList)[z.1.2.2.2]
      actualLiteralHighLiftEndpoint ctx G (η k) (L k) (e k) (T k) word.2 W Amp₂ shellEmbedRight (-z.2)
    ∀ (hμ₁ : ∀ᵐ u ∂μ₁,u∈closedBall (0:E) Rloc)
      (hμ₂ : ∀ᵐ w ∂μ₂,w∈closedBall (0:E) Rloc)
      (hLoss : (κ.1*κ.2.1)*(volume.restrict (Icc ((2:ℝ)^v/2) (2*(2:ℝ)^v))).real univ*
        ((μ₁.real univ)*(μ₂.real univ))^2≤Qscale^Loss)
      (hjet₁ : ∀ x w,‖w‖=1→∀ k≤4*(j+1)+(n+1),‖iteratedFDeriv ℝ k (fun z=>a₁ (x,z)) w‖≤Aamp*W^k)
      (hjet₂ : ∀ x w,‖w‖=1→∀ k≤4*(j+1)+(n+1),‖iteratedFDeriv ℝ k (fun z=>a₂ (x,z)) w‖≤Bamp*W^k)
      (hB : ∀ z,Nonempty (ActualLiteralHighBOutput ctx a t p v i P Q (u₁ z) (u₂ z) KB EB)),
      ∃ z, ∃ out : ActualLiteralHighBOutput ctx a t p v i P Q (u₁ z) (u₂ z) KB EB,
        out.child.valid ∧ ActualNamedStep ctx.profile ctx.q ctx.s Ndepth
          (ActualLiteralFullState.frame (.raw (.positive a t i P Q) : ActualLiteralFullState E (EuclideanSpace ℝ (Fin n)) (n+1)))
          out.child.frame .high ∧
        ENNReal.ofReal ((2:ℝ)^a)⁻¹*(∫⁻ r in Icc ((2:ℝ)^v/2) (2*(2:ℝ)^v),
           ‖shellPhysicalTargetAggregate μ₁ μ₂ (fun x=>D (shellCellFrame κ x))
             (fun x : E×E=>a₁ (x.1,w₀ (shellCellFrame κ x))*star (a₂ (x.2,w₀ (shellCellFrame κ x)))) n ((2:ℝ)^a) r‖ₑ^2) ≤
        2*(ENNReal.ofReal ((2:ℝ)^n)*
          (2*((Fintype.card (ShellWordTag S (j+1)):ℝ≥0∞)^2*
            ((separationMeasure (V:=ShellPairSpace E) univ)^2*((ENNReal.ofReal Cgeom)^2*((shellGnomonicEnergyCost (Module.finrank ℝ E) Md)^2*
             ((ENNReal.ofReal (Amp₁*Amp₂))^2*ENNReal.ofReal (KB*(2*ctx.fullEnergy out.child)+EB)))))))+
          ENNReal.ofReal (((Cinv*d₀^(-(n:ℝ)/2))*((2:ℝ)^(4*(j+1)+(n+1))*Aamp*Bamp))^2*Qscale^(-Tloss))) := by
  dsimp only
  intro hμ₁ hμ₂ hLoss hjet₁ hjet₂ hB
  let F := actualLowPhysicalLeftCoord κ hκ₁.ne' hκ₂.ne'
  let G := actualLowPhysicalRightCoord κ hκ₁.ne' hκ₂.ne'
  let X := SuffixParent ctx.basis ctx.origin ctx.cube P
  let Y := SuffixParent ctx.basis ctx.origin ctx.cube Q
  let ρ := ctx.measure.map F.symm
  let ν := ctx.measure.map G.symm
  let X' := F.symm '' X
  let Y' := G.symm '' Y
  let a₁ := fun z : E×E=>(actualLowPhysicalEndpointMask Ndepth ctx.basis ctx.origin ctx.cube ctx.profile ctx.q a t i ctx.tests ctx.pole (F z.1,z.2):ℂ)
  let a₂ := fun z : E×E=>(actualLowPhysicalEndpointMask Ndepth ctx.basis ctx.origin ctx.cube ctx.profile ctx.q a t i ctx.tests ctx.pole (G z.1,z.2):ℂ)
  let u₁ := fun z : ShellWordTag S (j+1)×ShellPairSpace E=>
    let k := z.1.1
    let word := (endpointWordSplits z.1.2.2.1.1.toList)[z.1.2.2.2]
    actualLiteralHighLiftEndpoint ctx F (η k) (L k) (e k) (T k) word.1 W Amp₁ shellEmbedLeft z.2
  let u₂ := fun z : ShellWordTag S (j+1)×ShellPairSpace E=>
    let k := z.1.1
    let word := (endpointWordSplits z.1.2.2.1.1.toList)[z.1.2.2.2]
    actualLiteralHighLiftEndpoint ctx G (η k) (L k) (e k) (T k) word.2 W Amp₂ shellEmbedRight (-z.2)
  obtain ⟨z,out,hvalid,hframe,hpay⟩ := actualLiteralHighB_select ctx a t p v i P Q u₁ u₂ hwidth ht hp hhalf hpv hvt hnear hMp KB EB hKB hB
  refine ⟨z,out,hvalid,hframe,?_⟩
  have hmask := actualLowPhysicalEndpointMask_measurable Ndepth ctx.basis ctx.origin ctx.cube ctx.profile ctx.q a t i ctx.tests ctx.pole
  have ha₁ : Measurable a₁ := Complex.continuous_ofReal.measurable.comp
    (hmask.comp ((F.measurable.comp measurable_fst).prodMk measurable_snd))
  have ha₂ : Measurable a₂ := Complex.continuous_ofReal.measurable.comp
    (hmask.comp ((G.measurable.comp measurable_fst).prodMk measurable_snd))
  have hs₁ : ∀ x, ContDiff ℝ ∞ (fun w=>a₁ (x,w)) := fun x=>Complex.ofRealCLM.contDiff.comp
    (actualLowPhysicalEndpointMask_angle_smooth Ndepth ctx.basis ctx.origin ctx.cube ctx.profile ctx.q a t i ctx.tests ctx.pole (F x))
  have hs₂ : ∀ x, ContDiff ℝ ∞ (fun w=>a₂ (x,w)) := fun x=>Complex.ofRealCLM.contDiff.comp
    (actualLowPhysicalEndpointMask_angle_smooth Ndepth ctx.basis ctx.origin ctx.cube ctx.profile ctx.q a t i ctx.tests ctx.pole (G x))
  let Cnamed := ENNReal.ofReal (KB*(2*ctx.fullEnergy out.child)+EB)
  have hnamed (tag : ShellWordTag S (j+1)) (ξ : ShellPairSpace E) :
      let spl := (endpointWordSplits tag.2.2.1.1.toList)[tag.2.2.2]
      let b₁ := shellActualSphereLift (η tag.1) (L tag.1) (e tag.1) (T tag.1) spl.1 a₁ W
      let b₂ := shellActualSphereLift (η tag.1) (L tag.1) (e tag.1) (T tag.1) spl.2 a₂ W
      shellNamedH ρ ν X' Y' (ctx.mass a) (ctx.mass a)
        (fun z => Φ κ.1 (z.1,κ.1 • (κ.2.2.1+κ.2.1 • z.2)))
        (fun z => Φ κ.1 (z.1,κ.1 • (κ.2.2.1+κ.2.1 • (κ.2.2.2+z.2))))
        (fun z=>Amp₁⁻¹ • shellGraphCarrier shellEmbedLeft ξ b₁ z)
        (fun z=>Amp₂⁻¹ • shellGraphCarrier shellEmbedRight (-ξ) b₂ z) (n+1) ((κ.1*κ.2.1)⁻¹) ((2:ℝ)^v)≤Cnamed := by
    dsimp only
    rw [hscale,←hΦeq]
    let spl := (endpointWordSplits tag.2.2.1.1.toList)[tag.2.2.2]
    have H := actualLiteralNamedHigh_normalizedH_eq ctx hq a t v i F G P Q hM hΦ
      (η tag.1) (hη tag.1) (hηc tag.1) (L tag.1) (e tag.1) (T tag.1) (hsupp tag.1)
      spl.1 spl.2 W Amp₁ Amp₂ shellEmbedLeft shellEmbedRight
      (by exact shellEmbedLeft_measurable) (by exact shellEmbedRight_measurable) ξ (-ξ)
    change _ = actualLiteralHighParentH ctx a t v i P Q (u₁ (tag,ξ)) (u₂ (tag,ξ)) at H
    have H' := hpay (tag,ξ)
    rw [←H] at H'
    simpa only [ρ,ν,X',Y',a₁,a₂,X,Y,F,G,spl,Cnamed,actualLowPhysicalLeftCoord_apply,actualLowPhysicalRightCoord_apply] using H'
  have H := hA κ hκ hκ₁ hκε hκ₂ hgeom ρ ν X' Y' hM hM hμ₁ hμ₂
    a₁ a₂ ha₁ ha₂ hs₁ hs₂ (R:=(2:ℝ)^v) (by positivity) hW hAamp hBamp hQ hq₀ hq₁ hqδ hsmall
    hpow hWpow hLoss hjet₁ hjet₂ hAmp₁ hAmp₂ Cnamed hnamed
  simpa only [hscale] using H

end
end Falconer
