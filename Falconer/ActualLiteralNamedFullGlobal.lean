import Falconer.ActualLiteralNamedFullCarrier
import Falconer.ActualNamedDescentCompensate

open Set MeasureTheory Metric
open scoped ENNReal BigOperators
namespace Falconer
noncomputable section
open Classical
set_option maxHeartbeats 600000
variable {E V : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {d N : ℕ}

/-- The actual family permits only valid original states, retaining
an arbitrary additional measurable/analytic admissibility condition
fixed once for the whole recursion. Neither the energy nor the
frame is a free input to the numerical descent. -/
abbrev ActualLiteralAdmissible (E V : Type) (d : ℕ)
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    (good : ActualLiteralFullState E V d→Prop) :=
  {x : ActualLiteralFullState E V d // x.valid ∧ good x}

/-- The finite child family carries actual named-frame certificates.
For a local rule the requested coefficient inequality is on the
literal D/H of the same fixed context, not on an external assignment
of energies. No claim is made that the remaining analytic premises
are discharged merely by providing this interface. -/
structure ActualLiteralLocalFamily (ctx : ActualLiteralNamedContext E d N)
    (good : ActualLiteralFullState E V d→Prop) (R err common expensive termLoss : ℝ) where
  child : ActualLiteralAdmissible E V d good→Finset (ActualLiteralAdmissible E V d good)
  loss : ActualLiteralAdmissible E V d good→ℝ
  branch : ActualLiteralAdmissible E V d good→ℝ
  kind : ActualLiteralAdmissible E V d good→ActualLiteralAdmissible E V d good→FalconerStep
  loss_nonneg : ∀ (x : ActualLiteralAdmissible E V d good),0≤loss x
  branch_nonneg : ∀ (x : ActualLiteralAdmissible E V d good),0≤branch x
  count : ∀ (x : ActualLiteralAdmissible E V d good), ((child x).card:ℝ)≤R^(branch x)
  step_frame : ∀ (x y : ActualLiteralAdmissible E V d good),y∈child x→ActualNamedStep ctx.profile ctx.q ctx.s N x.val.frame y.val.frame (kind x y)
  step_energy : ∀ (x : ActualLiteralAdmissible E V d good),(child x).Nonempty→
    ctx.fullEnergy x.val≤(∑ y∈child x,R^(-2*(ctx.profile y.val.frame.start-ctx.profile x.val.frame.start)+
      actualNamedStepCost ctx.profile x.val.frame y.val.frame (kind x y)+loss x)*ctx.fullEnergy y.val)+err
  complete : ∀ (x : ActualLiteralAdmissible E V d good),x.val.frame.start+100*ctx.q<x.val.frame.finish→(child x).Nonempty
  terminal : ∀ (x : ActualLiteralAdmissible E V d good),x.val.frame.finish≤x.val.frame.start+100*ctx.q→ctx.fullEnergy x.val≤R^termLoss
  low_budget : ∀ (x y : ActualLiteralAdmissible E V d good),y∈child x→kind x y=.low→loss x+branch x≤common
  other_budget : ∀ (x y : ActualLiteralAdmissible E V d good),y∈child x→kind x y≠.low→loss x+branch x≤common+expensive

/-- The globally descended energy is literally the fixed original
D/H measure, distance, phase, model, tests and derivative metadata.
All local analytic hypotheses remain distinguishable in the explicit
family evidence (and are not replaced by assigned energy values). -/
theorem ActualLiteralLocalFamily.global
    (ctx : ActualLiteralNamedContext E d N)
    (good : ActualLiteralFullState E V d→Prop)
    {R err common expensive termLoss l : ℝ} (hR : 1≤R) (herr : 0≤err)
    (hc : 0≤common) (he : 0≤expensive) (hl : 0≤l)
    (hq : 0<ctx.q) (hs : 0<ctx.s) (hsq : ctx.s≤ctx.q)
    (hLip : ∀ m n : ℕ,m≤n→|ctx.profile n-ctx.profile m|≤l*((n:ℝ)-m))
    (data : ActualLiteralLocalFamily ctx good R err common expensive termLoss)
    (x : ActualLiteralAdmissible E V d good) (hx : x.val.frame.finish≤N) :
    let M := 4*(N/ctx.q)+5
    let K := M+N/ctx.s
    actualFramePaidEnergy ctx.profile l ctx.q R x.val.frame (ctx.fullEnergy x.val) ≤
      R^((K:ℝ)*common+(M:ℝ)*expensive)*
        (R^(l*(10*ctx.q)+termLoss)+(K:ℝ)*(R^(l*(10*ctx.q))*err)) := by
  exact actual_named_descent_raw_global data.child (fun x=>ctx.fullEnergy x.val) data.loss data.branch
    (fun x=>x.val.frame) data.kind ctx.profile l hLip ctx.q ctx.s N hq hs hsq hl
    hR herr hc he (fun x=>ctx.fullEnergy_nonneg x.val) data.loss_nonneg data.branch_nonneg data.count
    (fun x=>x.property.1.2.2) data.step_frame data.step_energy data.complete data.terminal
    data.low_budget data.other_budget x hx

end
end Falconer
