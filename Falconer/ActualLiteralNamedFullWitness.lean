import Falconer.ActualLiteralNamedFullGlobal

open Set MeasureTheory Metric
open scoped ENNReal BigOperators
namespace Falconer
noncomputable section
open Classical
variable {E V : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {d N : ℕ}

/-- Finite local output for one actually admissible literal state.
The individual geometric/analytic rules provide these local
witnesses, possibly selecting actual maximal or near-maximal children. -/
structure ActualLiteralLocalWitness (ctx : ActualLiteralNamedContext E d N)
    (good : ActualLiteralFullState E V d→Prop) (R err common expensive : ℝ)
    (x : ActualLiteralAdmissible E V d good) where
  child : Finset (ActualLiteralAdmissible E V d good)
  loss : ℝ
  branch : ℝ
  kind : ActualLiteralAdmissible E V d good→FalconerStep
  loss_nonneg : 0≤loss
  branch_nonneg : 0≤branch
  count : (child.card:ℝ)≤R^branch
  step_frame : ∀ (y : ActualLiteralAdmissible E V d good),y∈child→
      ActualNamedStep ctx.profile ctx.q ctx.s N x.val.frame y.val.frame (kind y)
  step_energy : child.Nonempty→
    ctx.fullEnergy x.val≤(∑ y∈child,R^(-2*(ctx.profile y.val.frame.start-ctx.profile x.val.frame.start)+
      actualNamedStepCost ctx.profile x.val.frame y.val.frame (kind y)+loss)*ctx.fullEnergy y.val)+err
  complete : x.val.frame.start+100*ctx.q<x.val.frame.finish→child.Nonempty
  low_budget : ∀ y∈child,kind y=.low→loss+branch≤common
  other_budget : ∀ y∈child,kind y≠.low→loss+branch≤common+expensive

def ActualLiteralLocalWitness.terminal (ctx : ActualLiteralNamedContext E d N)
    (good : ActualLiteralFullState E V d→Prop) (R err common expensive : ℝ)
    (x : ActualLiteralAdmissible E V d good)
    (hx : ¬ x.val.frame.start+100*ctx.q<x.val.frame.finish) :
    ActualLiteralLocalWitness ctx good R err common expensive x where
  child := ∅
  loss := 0
  branch := 0
  kind := fun _=>.low
  loss_nonneg := le_rfl
  branch_nonneg := le_rfl
  count := by simp
  step_frame := fun _ h=>False.elim (by simpa using h)
  step_energy := fun h=>False.elim (by simpa using h)
  complete := fun h=>False.elim (hx h)
  low_budget := fun _ h=>False.elim (by simpa using h)
  other_budget := fun _ h=>False.elim (by simpa using h)

/-- Assemble a single global actual family from per-state local
geometric/analytic existence, without asking for an a priori
persistent choice of children or branch graph. -/
def actualLiteralLocalFamily_of_witness
    (ctx : ActualLiteralNamedContext E d N)
    (good : ActualLiteralFullState E V d→Prop) (R err common expensive termLoss : ℝ)
    (hLocal : ∀ (x : ActualLiteralAdmissible E V d good),
      x.val.frame.start+100*ctx.q<x.val.frame.finish→
        Nonempty (ActualLiteralLocalWitness ctx good R err common expensive x))
    (hTerm : ∀ (x : ActualLiteralAdmissible E V d good),
      x.val.frame.finish≤x.val.frame.start+100*ctx.q→ctx.fullEnergy x.val≤R^termLoss) :
    ActualLiteralLocalFamily ctx good R err common expensive termLoss := by
  let data := fun x : ActualLiteralAdmissible E V d good=>
    if h : x.val.frame.start+100*ctx.q<x.val.frame.finish then Classical.choice (hLocal x h)
    else ActualLiteralLocalWitness.terminal ctx good R err common expensive x h
  exact {
    child := fun x=>(data x).child
    loss := fun x=>(data x).loss
    branch := fun x=>(data x).branch
    kind := fun x y=>(data x).kind y
    loss_nonneg := fun x=>(data x).loss_nonneg
    branch_nonneg := fun x=>(data x).branch_nonneg
    count := fun x=>(data x).count
    step_frame := fun x=>(data x).step_frame
    step_energy := fun x=>(data x).step_energy
    complete := fun x=>(data x).complete
    terminal := hTerm
    low_budget := fun x=>(data x).low_budget
    other_budget := fun x=>(data x).other_budget
  }

theorem actualLiteralLocalWitness_global
    (ctx : ActualLiteralNamedContext E d N)
    (good : ActualLiteralFullState E V d→Prop)
    {R err common expensive termLoss l : ℝ} (hR : 1≤R) (herr : 0≤err)
    (hc : 0≤common) (he : 0≤expensive) (hl : 0≤l)
    (hq : 0<ctx.q) (hs : 0<ctx.s) (hsq : ctx.s≤ctx.q)
    (hLip : ∀ m n : ℕ,m≤n→|ctx.profile n-ctx.profile m|≤l*((n:ℝ)-m))
    (hLocal : ∀ (x : ActualLiteralAdmissible E V d good),
      x.val.frame.start+100*ctx.q<x.val.frame.finish→
        Nonempty (ActualLiteralLocalWitness ctx good R err common expensive x))
    (hTerm : ∀ (x : ActualLiteralAdmissible E V d good),
      x.val.frame.finish≤x.val.frame.start+100*ctx.q→ctx.fullEnergy x.val≤R^termLoss)
    (x : ActualLiteralAdmissible E V d good) (hx : x.val.frame.finish≤N) :
    let M := 4*(N/ctx.q)+5
    let K := M+N/ctx.s
    actualFramePaidEnergy ctx.profile l ctx.q R x.val.frame (ctx.fullEnergy x.val) ≤
      R^((K:ℝ)*common+(M:ℝ)*expensive)*
        (R^(l*(10*ctx.q)+termLoss)+(K:ℝ)*(R^(l*(10*ctx.q))*err)) := by
  exact ActualLiteralLocalFamily.global ctx good hR herr hc he hl hq hs hsq hLip
    (actualLiteralLocalFamily_of_witness ctx good R err common expensive termLoss hLocal hTerm) x hx

end
end Falconer
