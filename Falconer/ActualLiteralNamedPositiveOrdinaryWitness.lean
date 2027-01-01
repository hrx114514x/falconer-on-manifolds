import Falconer.ActualLiteralNamedLowStopTransfer
import Falconer.ActualLiteralNamedFullSelectPair

open Set MeasureTheory Metric Filter
open scoped ENNReal Interval BigOperators
namespace Falconer
noncomputable section
open Classical
set_option maxHeartbeats 500000
variable {E V : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- The ordinary positive rule combines the verified genuine
low-stop/low shells and actual high remainder. It yields a global
local witness by comparing weighted true children, retaining their
distinct profile loss budgets. No terminal-frequency constant is
charged as a small remainder and no high loss charged to low paths. -/
theorem actualLiteralPositive_ordinary_witness :
    ∃ Cstar : ℝ, 0≤Cstar ∧ ∀ {d N : ℕ} [Nontrivial E]
    (ctx : ActualLiteralNamedContext E d N) [IsFiniteMeasure ctx.measure]
    (good : ActualLiteralFullState E V d→Prop)
    (a t p v i n : ℕ) (hwidth : a+100*ctx.q<t) (ht : t≤N)
    (hp : IsSelectedRepresentative ctx.profile ctx.q N a t p) (hhalf : 2*p≤a+t)
    (hav : a≤v) (hvt : v+ctx.s≤t)
    (P Q : List (Fin d→Bool)) (hP : P.length=a) (hQ : Q.length=a)
    (hgood : good (.raw (.positive a t i P Q)))
    (hgoodLow : ∀ j∈Finset.Icc a v,good (.raw (.positive a j (i+1) P Q)))
    (hM : 0<ctx.mass a) (hD : Measurable ctx.distance)
    (dmin dmax : ℝ) (hdmin : 0<dmin) (hdmax : 0<dmax)
    (hsep : ∀ xy : SuffixParent ctx.basis ctx.origin ctx.cube P×SuffixParent ctx.basis ctx.origin ctx.cube Q,
      dmin≤(2:ℝ)^a*ctx.distance (xy.1,xy.2) ∧ (2:ℝ)^a*ctx.distance (xy.1,xy.2)≤dmax)
    (hG : MeasurableSet (actualSuffixTestRelation ctx.profile ctx.q a t i ctx.tests
      (suffixParentLeaf ctx.basis ctx.origin ctx.cube P N) (suffixParentLeaf ctx.basis ctx.origin ctx.cube Q N) (ctx.directionOn P Q)))
    (hG' : ∀ j,MeasurableSet (actualSuffixTestRelation ctx.profile ctx.q a j (i+1) ctx.tests
      (suffixParentLeaf ctx.basis ctx.origin ctx.cube P N) (suffixParentLeaf ctx.basis ctx.origin ctx.cube Q N) (ctx.directionOn P Q)))
    (hC : 2*Real.pi≤ctx.cutoff) (hCstop : dmax-dmin≤ctx.cutoff)
    (z : ActualLiteralAdmissible E V d good)
    (hframe : ActualNamedStep ctx.profile ctx.q ctx.s N
      (ActualLiteralFullState.frame (.raw (.positive a t i P Q) : ActualLiteralFullState E V d)) z.val.frame .high)
    (KH EH R err common expensive lossL lossH η : ℝ) (hR : 0<R)
    (hKH : 0≤KH) (hEH : 0≤EH) (hLossL : 0≤lossL) (hLossH : 0≤lossH) (hη : 0≤η) (htwo : 2≤R^η)
    (hlo : lossL+η≤common) (hhi : lossH+η≤common+expensive),
    let parent : ActualLiteralFullState E V d := .raw (.positive a t i P Q)
    let x : ActualLiteralAdmissible E V d good := ⟨parent,⟨hP,hQ,show a≤t by omega⟩,hgood⟩
    let μ := ctx.measure.comap ((↑):SuffixParent ctx.basis ctx.origin ctx.cube P→E)
    let ν := ctx.measure.comap ((↑):SuffixParent ctx.basis ctx.origin ctx.cube Q→E)
    let D' := fun xy : SuffixParent ctx.basis ctx.origin ctx.cube P×SuffixParent ctx.basis ctx.origin ctx.cube Q=>ctx.distance (xy.1,xy.2)
    let m := (μ.prod ν).withDensity
      (actualLowOriginalDensity ctx.profile ctx.q a t i n (ctx.mass a) D' ctx.tests ctx.pole
        (suffixParentLeaf ctx.basis ctx.origin ctx.cube P N) (suffixParentLeaf ctx.basis ctx.origin ctx.cube Q N) (ctx.directionOn P Q))
    let Cpar := 2*ctx.cutoff/((2/Real.pi)^2*(dmax^(-(n:ℝ)/2))^2)
    ∀ (hhigh : ((2:ℝ)^a)⁻¹*(∫ r in ((2:ℝ)^v)..((2:ℝ)^t),lowDistanceEnergy m D' r) ≤ KH*ctx.fullEnergy z.val+EH)
      (hcoefL : Cpar*((dmin^(-(n:ℝ)/2))^2*(1+Cstar*((v-a:ℕ):ℝ)))≤R^lossL)
      (hcoefH : Cpar*KH≤R^(actualLiteralRawExponent ctx parent z.val .high lossH))
      (hErr : Cpar*EH≤err),
      Nonempty (ActualLiteralLocalWitness ctx good R err common expensive x) := by
  obtain ⟨Cstar,hCstar,H⟩ := actualLiteralNamedLow_stop_transfer (E:=E)
  refine ⟨Cstar,hCstar,?_⟩
  intro d N inst ctx iρ good a t p v i n hw ht hp hh hav hvt P Q hP hQ hgood hgoodLow hM hD dmin dmax hdmin hdmax hsep hG hG' hC hCstop z hframe KH EH R err common expensive lossL lossH η hR hKH hEH hLossL hLossH hη htwo hlo hhi
  dsimp only
  intro hhigh hcoefL hcoefH hErr
  obtain ⟨j,hj,hvalid,hstep,hupper⟩ := H ctx a t p v i n hw ht hp hh hav hvt P Q hP hQ hM hD
    dmin dmax hdmin hdmax hsep hG hG' hC hCstop
  let x : ActualLiteralAdmissible E V d good := ⟨.raw (.positive a t i P Q),⟨hP,hQ,show a≤t by omega⟩,hgood⟩
  let y : ActualLiteralAdmissible E V d good := ⟨.raw (.positive a j (i+1) P Q),hvalid,hgoodLow j hj⟩
  let Cpar := 2*ctx.cutoff/((2/Real.pi)^2*(dmax^(-(n:ℝ)/2))^2)
  let CL := (dmin^(-(n:ℝ)/2))^2*(1+Cstar*((v-a:ℕ):ℝ))
  have hCp : 0≤Cpar := by
    have hc' : 0≤ctx.cutoff := (by positivity : 0≤2*Real.pi).trans hC
    dsimp [Cpar]
    positivity
  have hupper' : ctx.fullEnergy x.val≤Cpar*(CL*ctx.fullEnergy y.val+(KH*ctx.fullEnergy z.val+EH)) :=
    hupper.trans (mul_le_mul_of_nonneg_left (add_le_add_left hhigh _) hCp)
  have hrawL : actualLiteralRawExponent ctx x.val y.val .low lossL=lossL := by
    simp [actualLiteralRawExponent,x,y,ActualLiteralFullState.frame,ActualLiteralNamedState.frame,ActualDescentFrame.start,actualNamedStepCost]
  have hpay : ctx.fullEnergy x.val≤R^(actualLiteralRawExponent ctx x.val y.val .low lossL)*ctx.fullEnergy y.val+
      R^(actualLiteralRawExponent ctx x.val z.val .high lossH)*ctx.fullEnergy z.val+err := by
    rw [hrawL]
    calc
      _ ≤ _ := hupper'
      _ = (Cpar*CL)*ctx.fullEnergy y.val+(Cpar*KH)*ctx.fullEnergy z.val+Cpar*EH := by ring
      _ ≤ _ := add_le_add (add_le_add (mul_le_mul_of_nonneg_right hcoefL (ctx.fullEnergy_nonneg _))
        (mul_le_mul_of_nonneg_right hcoefH (ctx.fullEnergy_nonneg _))) hErr
  exact actualLiteralLocalWitness.select_pair ctx good R err common expensive hR x y z .low .high lossL lossH η
    hLossL hLossH hη htwo hstep hframe hpay (fun _=>hlo) (fun h=>False.elim (h rfl))
    (fun h=>by cases h) (fun _=>hhi)

end
end Falconer
