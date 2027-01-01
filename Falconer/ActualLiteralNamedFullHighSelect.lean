import Falconer.ActualLiteralNamedFullDominance

open Set MeasureTheory Metric
open scoped ENNReal BigOperators
namespace Falconer
noncomputable section
open Classical
variable {E V : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {d N : ℕ}

def actualLiteralHighParentH (ctx : ActualLiteralNamedContext E d N)
    (a t v i : ℕ) (P Q : List (Fin d→Bool)) (u₁ u₂ : ActualLiteralLiftedEndpoint E V) : ℝ≥0∞ :=
  shellNamedH ctx.measure ctx.measure (SuffixParent ctx.basis ctx.origin ctx.cube P)
    (SuffixParent ctx.basis ctx.origin ctx.cube Q) (ctx.mass a) (ctx.mass a) ctx.phase ctx.phase
    (u₁.symbol ctx a t a i) (u₂.symbol ctx a t a i) d ((2:ℝ)^a) ((2:ℝ)^v)

/-- A genuine high-B output contains the actual descendant labels
and actual persistent subwords, not an independently assigned H
upper bound. The exact high B proof supplies pay and the unit
symbol bounds from the fixed metadata envelope. -/
structure ActualLiteralHighBOutput (ctx : ActualLiteralNamedContext E d N)
    (a t p v i : ℕ) (P Q : List (Fin d→Bool)) (u₁ u₂ : ActualLiteralLiftedEndpoint E V)
    (KB EB : ℝ) where
  left : List (Fin d→Bool)
  right : List (Fin d→Bool)
  leftWord : Fin (endpointWordSplits u₁.word).length
  rightWord : Fin (endpointWordSplits u₂.word).length
  left_len : left.length=p
  right_len : right.length=p
  left_prefix : left.take a=P
  right_prefix : right.take a=Q
  left_bound : ∀ x (w : DirectionSphere E), ‖(u₁.childWord leftWord).symbol ctx a t p i (x,w)‖≤1
  right_bound : ∀ x (w : DirectionSphere E), ‖(u₂.childWord rightWord).symbol ctx a t p i (x,w)‖≤1
  pay : actualLiteralHighParentH ctx a t v i P Q u₁ u₂ ≤
    ENNReal.ofReal (KB*ctx.fullEnergy (.lifted a t p v i left right
      (u₁.childWord leftWord) (u₂.childWord rightWord))+EB)

def ActualLiteralHighBOutput.child
    {ctx : ActualLiteralNamedContext E d N} {a t p v i : ℕ} {P Q : List (Fin d→Bool)}
    {u₁ u₂ : ActualLiteralLiftedEndpoint E V} {KB EB : ℝ}
    (x : ActualLiteralHighBOutput ctx a t p v i P Q u₁ u₂ KB EB) : ActualLiteralFullState E V d :=
  .lifted a t p v i x.left x.right (u₁.childWord x.leftWord) (u₂.childWord x.rightWord)

/-- Select one actual high child uniformly controlling every actual A
word and Fourier modulation. The B coefficient is paid by that child's
literal energy (up to an unavoidable factor two instead of assuming
a maximum over an infinite Fourier family). -/
theorem actualLiteralHighB_select {I : Type*} [Nonempty I]
    (ctx : ActualLiteralNamedContext E d N) [IsFiniteMeasure ctx.measure]
    [IsFiniteMeasure ((volume : Measure E).toSphere)]
    (a t p v i : ℕ) (P Q : List (Fin d→Bool)) (u₁ u₂ : I→ActualLiteralLiftedEndpoint E V)
    (hwidth : a+100*ctx.q<t) (ht : t≤N)
    (hp : IsSelectedRepresentative ctx.profile ctx.q N a t p) (hhalf : 2*p≤a+t)
    (hpv : p≤v) (hvt : v≤t) (hnear : t-v<ctx.s) (hM : 0<ctx.mass p)
    (KB EB : ℝ) (hKB : 0≤KB)
    (hB : ∀ j, Nonempty (ActualLiteralHighBOutput ctx a t p v i P Q (u₁ j) (u₂ j) KB EB)) :
    ∃ j, ∃ out : ActualLiteralHighBOutput ctx a t p v i P Q (u₁ j) (u₂ j) KB EB,
      out.child.valid ∧ ActualNamedStep ctx.profile ctx.q ctx.s N
      (ActualLiteralFullState.frame (.raw (.positive a t i P Q) : ActualLiteralFullState E V d))
      out.child.frame .high ∧
      (∀ k,actualLiteralHighParentH ctx a t v i P Q (u₁ k) (u₂ k) ≤
        ENNReal.ofReal (KB*(2*ctx.fullEnergy out.child)+EB)) := by
  let data := fun j=>Classical.choice (hB j)
  obtain ⟨j,hj⟩ := actualLiteralLifted_family_dominant ctx a t p v i
    (fun j=>(data j).left) (fun j=>(data j).right)
    (fun j=>(u₁ j).childWord (data j).leftWord) (fun j=>(u₂ j).childWord (data j).rightWord)
    hM (fun j=>(data j).left_bound) (fun j=>(data j).right_bound)
  refine ⟨j,data j,⟨(data j).left_len,(data j).right_len,hpv⟩,ActualNamedStep.high hwidth ht hp hhalf hpv hvt hnear,?_⟩
  intro k
  have H := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hj k)
  rw [ENNReal.toReal_ofReal (mul_nonneg (by norm_num) (ctx.fullEnergy_nonneg _))] at H
  change ctx.fullEnergy (data k).child≤2*ctx.fullEnergy (data j).child at H
  exact (data k).pay.trans (ENNReal.ofReal_le_ofReal (by
    exact add_le_add_right (mul_le_mul_of_nonneg_left H hKB) EB))

end
end Falconer
