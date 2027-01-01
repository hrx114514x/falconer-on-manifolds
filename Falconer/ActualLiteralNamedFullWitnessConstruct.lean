import Falconer.ActualLiteralNamedFullWitness

open Set MeasureTheory Metric
open scoped ENNReal BigOperators
namespace Falconer
noncomputable section
open Classical
variable {E V : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {d N : ℕ}

def actualLiteralRawExponent (ctx : ActualLiteralNamedContext E d N)
    (x y : ActualLiteralFullState E V d) (kind : FalconerStep) (loss : ℝ) : ℝ :=
  -2*(ctx.profile y.frame.start-ctx.profile x.frame.start)+actualNamedStepCost ctx.profile x.frame y.frame kind+loss

/-- A genuine selected local child (e.g. suffix/direct after maximum
selection) yields full local evidence with zero branching loss. -/
def actualLiteralLocalWitness.single
    (ctx : ActualLiteralNamedContext E d N) (good : ActualLiteralFullState E V d→Prop)
    (R err common expensive : ℝ) (x y : ActualLiteralAdmissible E V d good)
    (k : FalconerStep) (loss : ℝ) (hloss : 0≤loss)
    (hframe : ActualNamedStep ctx.profile ctx.q ctx.s N x.val.frame y.val.frame k)
    (hpay : ctx.fullEnergy x.val≤R^(actualLiteralRawExponent ctx x.val y.val k loss)*ctx.fullEnergy y.val+err)
    (hlo : k=.low→loss≤common) (hhi : k≠.low→loss≤common+expensive) :
    ActualLiteralLocalWitness ctx good R err common expensive x where
  child := {y}
  loss := loss
  branch := 0
  kind := fun _=>k
  loss_nonneg := hloss
  branch_nonneg := le_rfl
  count := by simp
  step_frame := by
    intro z hz
    have he := Finset.mem_singleton.mp hz
    subst z
    exact hframe
  step_energy := by
    intro _
    simpa only [Finset.sum_singleton,actualLiteralRawExponent] using hpay
  complete := fun _=>Finset.singleton_nonempty y
  low_budget := fun _ _ hk=>by simpa using hlo hk
  other_budget := fun _ _ hk=>by simpa using hhi hk

/-- Two actually selected children (low + high, or near + far)
yield the exact two-term local sum. The caller pays only a
two-element branch count, with no artificial maximum energy state. -/
def actualLiteralLocalWitness.pair
    (ctx : ActualLiteralNamedContext E d N) (good : ActualLiteralFullState E V d→Prop)
    (R err common expensive : ℝ) (x y z : ActualLiteralAdmissible E V d good)
    (hne : y≠z) (k₁ k₂ : FalconerStep) (loss branch : ℝ) (hloss : 0≤loss) (hbranch : 0≤branch)
    (hcount : (2:ℝ)≤R^branch)
    (hframe₁ : ActualNamedStep ctx.profile ctx.q ctx.s N x.val.frame y.val.frame k₁)
    (hframe₂ : ActualNamedStep ctx.profile ctx.q ctx.s N x.val.frame z.val.frame k₂)
    (hpay : ctx.fullEnergy x.val≤R^(actualLiteralRawExponent ctx x.val y.val k₁ loss)*ctx.fullEnergy y.val+
      R^(actualLiteralRawExponent ctx x.val z.val k₂ loss)*ctx.fullEnergy z.val+err)
    (hlo₁ : k₁=.low→loss+branch≤common) (hhi₁ : k₁≠.low→loss+branch≤common+expensive)
    (hlo₂ : k₂=.low→loss+branch≤common) (hhi₂ : k₂≠.low→loss+branch≤common+expensive) :
    ActualLiteralLocalWitness ctx good R err common expensive x where
  child := {y,z}
  loss := loss
  branch := branch
  kind := fun w=>if w=y then k₁ else k₂
  loss_nonneg := hloss
  branch_nonneg := hbranch
  count := by simpa [Finset.card_pair hne] using hcount
  step_frame := by
    intro w hw
    rcases Finset.mem_insert.mp hw with he|he
    · subst w
      simpa using hframe₁
    · have he' := Finset.mem_singleton.mp he
      subst w
      simpa [hne.symm] using hframe₂
  step_energy := by
    intro _
    rw [Finset.sum_insert (show y∉({z}:Finset _) from by simpa),Finset.sum_singleton]
    simpa [actualLiteralRawExponent,hne.symm] using hpay
  complete := fun _=>⟨y,Finset.mem_insert_self _ _⟩
  low_budget := by
    intro w hw hk
    rcases Finset.mem_insert.mp hw with he|he
    · subst w
      exact hlo₁ (by simpa using hk)
    · have he' := Finset.mem_singleton.mp he
      subst w
      exact hlo₂ (by simpa [hne.symm] using hk)
  other_budget := by
    intro w hw hk
    rcases Finset.mem_insert.mp hw with he|he
    · subst w
      exact hhi₁ (by simpa using hk)
    · have he' := Finset.mem_singleton.mp he
      subst w
      exact hhi₂ (by simpa [hne.symm] using hk)

end
end Falconer
