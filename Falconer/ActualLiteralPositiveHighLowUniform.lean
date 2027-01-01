import Falconer.ActualLiteralNamedPositiveOrdinaryWitness
import Falconer.ActualLiteralHighRemainderGood
open Set MeasureTheory Metric
open scoped ENNReal Interval BigOperators
namespace Falconer
noncomputable section
open Classical
variable {E V:Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- Exact actual positive non-suffix branch. The low part chooses
the greatest literal original D child (including terminal zero
frequency); the high part selects the actual maximal valid lifted
child across the strict last s dyadic bands. The two payments
form one genuine local witness. -/
theorem actualLiteral_positive_high_low_uniform :
    ∃ Cstar:ℝ,0≤Cstar∧∀ {d N:ℕ}
      (ctx:ActualLiteralNamedContext E d N) [IsFiniteMeasure ctx.measure]
      (hq:0<ctx.q) (hs:0<ctx.s) (hsq:ctx.s≤ctx.q)
      (good:ActualLiteralFullState E V d→Prop)
      (a t p i n:ℕ) (hwidth:a+100*ctx.q<t) (ht:t≤N)
      (hp:IsSelectedRepresentative ctx.profile ctx.q N a t p) (hhalf:2*p≤a+t)
      (P Q:List (Fin d→Bool)) (hP:P.length=a) (hQ:Q.length=a)
      (gx:good (.raw (.positive a t i P Q)))
      (gy:∀ j∈Finset.Icc a (t-ctx.s),good (.raw (.positive a j (i+1) P Q)))
      (hM:0<ctx.mass a) (hD:Measurable ctx.distance) (hw:Measurable ctx.direction)
      (dmin dmax:ℝ) (hdmin:0<dmin) (hdmax:0<dmax)
      (hsep:∀ xy:SuffixParent ctx.basis ctx.origin ctx.cube P×SuffixParent ctx.basis ctx.origin ctx.cube Q,
        dmin≤(2:ℝ)^a*ctx.distance (xy.1,xy.2)∧(2:ℝ)^a*ctx.distance (xy.1,xy.2)≤dmax)
      (hG:MeasurableSet (actualSuffixTestRelation ctx.profile ctx.q a t i ctx.tests
        (suffixParentLeaf ctx.basis ctx.origin ctx.cube P N) (suffixParentLeaf ctx.basis ctx.origin ctx.cube Q N) (ctx.directionOn P Q)))
      (hG':∀ j,MeasurableSet (actualSuffixTestRelation ctx.profile ctx.q a j (i+1) ctx.tests
        (suffixParentLeaf ctx.basis ctx.origin ctx.cube P N) (suffixParentLeaf ctx.basis ctx.origin ctx.cube Q N) (ctx.directionOn P Q)))
      (hC:2*Real.pi≤ctx.cutoff) (hCstop:dmax-dmin≤ctx.cutoff)
      (κ:ℝ×ℝ×E×E) (hκ₁:κ.1≠0) (hκ₂:κ.2.1≠0)
      (hscale:(κ.1*κ.2.1)⁻¹=(2:ℝ)^a)
      (Dframe:FixedFrameMorseParameter E→ℝ) (hDf:Measurable Dframe)
      (w₀:FixedFrameMorseParameter E→E) (hw₀:Measurable w₀)
      (hgeom:∀ x∈SuffixParent ctx.basis ctx.origin ctx.cube P,∀ y∈SuffixParent ctx.basis ctx.origin ctx.cube Q,
        let r:=shellCellFrame κ ((actualLowPhysicalLeftCoord κ hκ₁ hκ₂).symm x,(actualLowPhysicalRightCoord κ hκ₁ hκ₂).symm y)
        Dframe r=ctx.distance (x,y)∧w₀ r=(ctx.direction (x,y):E))
      (R err common expensive lossL lossH η KA errA:ℝ)
      (hR:0<R) (herrA:0≤errA) (hKA:0≤KA) (hLossL:0≤lossL) (hLossH:0≤lossH) (hη:0≤η)
      (htwo:2≤R^η) (hlo:lossL+η≤common) (hhi:lossH+η≤common+expensive),
      let v := t-ctx.s
      let F := actualLowPhysicalLeftCoord κ hκ₁ hκ₂
      let G := actualLowPhysicalRightCoord κ hκ₁ hκ₂
      let X := SuffixParent ctx.basis ctx.origin ctx.cube P
      let Y := SuffixParent ctx.basis ctx.origin ctx.cube Q
      let μ₁ := shellModelMeasure (ctx.measure.map F.symm) (F.symm '' X) (ctx.mass a)
      let μ₂ := shellModelMeasure (ctx.measure.map G.symm) (G.symm '' Y) (ctx.mass a)
      let a₁ := fun z:E×E=>(actualLowPhysicalEndpointMask N ctx.basis ctx.origin ctx.cube ctx.profile
        ctx.q a t i ctx.tests ctx.pole (F z.1,z.2):ℂ)
      let a₂ := fun z:E×E=>(actualLowPhysicalEndpointMask N ctx.basis ctx.origin ctx.cube ctx.profile
        ctx.q a t i ctx.tests ctx.pole (G z.1,z.2):ℂ)
      let Cpar := 2*ctx.cutoff/((2/Real.pi)^2*(dmax^(-(n:ℝ)/2))^2)
      (hcoefL:Cpar*((dmin^(-(n:ℝ)/2))^2*(1+Cstar*((v-a:ℕ):ℝ)))≤R^lossL)→
      (hcoefH:Cpar*((t-v:ℕ):ℝ)*KA≤R^(-2*(ctx.profile p-ctx.profile a)+profileIntervalCost ctx.profile p a p+lossH))→
      (hErr:Cpar*((t-v:ℕ):ℝ)*errA≤err)→
      (hA:∀ j∈Finset.Ico v t,∃ P' Q':List (Fin d→Bool),∃ u₁ u₂:ActualLiteralLiftedEndpoint E V,
        P'.length=p∧Q'.length=p∧P'.take a=P∧Q'.take a=Q∧
        good (.lifted a t p (j+1) i P' Q' u₁ u₂) ∧
        ENNReal.ofReal (((2:ℝ)^a)⁻¹)*(∫⁻ r in Icc ((2:ℝ)^(j+1)/2) (2*((2:ℝ)^(j+1))),
          ‖shellPhysicalTargetAggregate μ₁ μ₂ (fun z=>Dframe (shellCellFrame κ z))
            (fun z:E×E=>a₁ (z.1,w₀ (shellCellFrame κ z))*star (a₂ (z.2,w₀ (shellCellFrame κ z)))) n ((2:ℝ)^a) r‖ₑ^2)≤
            ENNReal.ofReal (KA*ctx.fullEnergy (.lifted a t p (j+1) i P' Q' u₁ u₂)+errA))→
      let x:ActualLiteralAdmissible E V d good := ⟨.raw (.positive a t i P Q),⟨hP,hQ,show a≤t by omega⟩,gx⟩
      Nonempty (ActualLiteralLocalWitness ctx good R err common expensive x) := by
  obtain ⟨Cstar,hCs,H⟩ := actualLiteralPositive_ordinary_witness (E:=E) (V:=V)
  refine ⟨Cstar,hCs,?_⟩
  intro d N ctx inst hq hs hsq good a t p i n hwidth ht hp hhalf P Q hP hQ gx gy hM hD hw dmin dmax hdmin hdmax hsep
    hG hG' hC hCstop κ hκ₁ hκ₂ hscale Dframe hDf w₀ hw₀ hgeom R err common expensive lossL lossH η KA errA
    hR herrA hKA hLossL hLossH hη htwo hlo hhi
  dsimp only
  intro hcoefL hcoefH hErr hA
  let v := t-ctx.s
  have hv : a≤v := by dsimp [v]; omega
  have hv' : v<t := by dsimp [v]; omega
  have hpv : p≤v+1 := by dsimp [v]; omega
  have hvs : v+ctx.s≤t := by dsimp [v]; omega
  have hslack : t-v≤ctx.s := by dsimp [v]; omega
  obtain ⟨j,hj,P',Q',u,w,hvalid,hpre₁,hpre₂,hgood,hframe,hpay⟩ :=
    actualLiteralHigh_remainder_select_good ctx a t p v i n hwidth ht hp hhalf hv' hpv hslack good P Q
      hM hD hw dmin hdmin (fun xy=>(hsep xy).1) κ hκ₁ hκ₂ hscale Dframe hDf w₀ hw₀ hgeom KA errA hKA herrA hA
  let z:ActualLiteralAdmissible E V d good := ⟨.lifted a t p (j+1) i P' Q' u w,hvalid,hgood⟩
  let KH := ((t-v:ℕ):ℝ)*KA
  let EH := ((t-v:ℕ):ℝ)*errA
  let X := SuffixParent ctx.basis ctx.origin ctx.cube P
  let Y := SuffixParent ctx.basis ctx.origin ctx.cube Q
  let μ := ctx.measure.comap ((↑):X→E)
  let ν := ctx.measure.comap ((↑):Y→E)
  let D' := fun xy : X×Y=>ctx.distance (xy.1,xy.2)
  let m := (μ.prod ν).withDensity
    (actualLowOriginalDensity ctx.profile ctx.q a t i n (ctx.mass a) D' ctx.tests ctx.pole
      (suffixParentLeaf ctx.basis ctx.origin ctx.cube P N) (suffixParentLeaf ctx.basis ctx.origin ctx.cube Q N) (ctx.directionOn P Q))
  have hpay' : ((2:ℝ)^a)⁻¹*(∫ r in ((2:ℝ)^v)..((2:ℝ)^t),lowDistanceEnergy m D' r)≤
      KH*ctx.fullEnergy z.val+EH := by
    simpa only [KH,EH,z,mul_add,mul_assoc] using hpay
  have hcoefH' : 2*ctx.cutoff/((2/Real.pi)^2*(dmax^(-(n:ℝ)/2))^2)*KH≤
      R^(actualLiteralRawExponent ctx (.raw (.positive a t i P Q)) z.val .high lossH) := by
    have heq : actualLiteralRawExponent ctx (.raw (.positive a t i P Q)) z.val .high lossH =
        -2*(ctx.profile p-ctx.profile a)+profileIntervalCost ctx.profile p a p+lossH := rfl
    rw [heq]
    dsimp [KH]
    simpa only [mul_assoc] using hcoefH
  have hErr' : 2*ctx.cutoff/((2/Real.pi)^2*(dmax^(-(n:ℝ)/2))^2)*EH≤err := by
    dsimp [EH]
    simpa only [mul_assoc] using hErr
  exact H ctx good a t p v i n hwidth ht hp hhalf hv hvs P Q hP hQ gx gy hM hD dmin dmax hdmin hdmax hsep
    hG hG' hC hCstop z hframe KH EH R err common expensive lossL lossH η hR
    (by dsimp [KH]; positivity) (by dsimp [EH];positivity) hLossL hLossH hη htwo hlo hhi hpay' hcoefL hcoefH' hErr'
end
end Falconer
