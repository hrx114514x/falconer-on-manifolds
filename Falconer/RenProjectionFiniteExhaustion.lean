import Falconer.RenExhaustionProjection
import Mathlib.MeasureTheory.Measure.Count

namespace Falconer
noncomputable section
open Classical Finset MeasureTheory Set
open scoped ENNReal
variable {X Z : Type*} [DecidableEq X] [DecidableEq Z]
  [MeasurableSpace Z] [Countable Z] [MeasurableSingletonClass Z]

/-- Actual discrete scalar law: its unnormalized counting measure
on the original mesh has exactly the finite bad-label cardinality.
No continuum or independent replacement law is introduced. -/
theorem renProjectionBad_count_restrict
    (Y : Finset ℤ) (F : Finset X) (π : ℤ→X→Z) (a : ℝ) (L : ℕ) :
    (Measure.count.restrict (Y:Set ℤ)) (renProjectionBad F π a L)=
      ENNReal.ofReal ((Y.filter fun y=>y∈renProjectionBad F π a L).card:ℝ) := by
  have hmeas := renProjectionBad_measurable F π (fun t=>measurable_of_countable _) a L
  rw [Measure.restrict_apply hmeas]
  have he : renProjectionBad F π a L∩(Y:Set ℤ)=
      ((Y.filter fun y=>y∈renProjectionBad F π a L):Set ℤ) := by ext y; simp [and_comm]
  rw [he,Measure.count_apply_finset]
  simp

/-- Exact indexed finite strong-exhaustion consequence of a weak
subset selection statement on every sufficiently large residual.
All scalar labels and all tube labels remain original finite sets. -/
theorem renProjection_finite_exhaustion
    (Y : Finset ℤ) (T : Finset X) (hT : T.Nonempty)
    (π : ℤ→X→Z) (β η γ θ a : ℝ) (hβ : 0≤β) (hγ : 0<γ)
    (hθ : 0≤θ) (hslack : θ<a-η-γ) (L L' : ℕ) (hLL : L'≤L)
    (hweak : ∀ F⊆T,η*(T.card:ℝ)<F.card → ∃ G⊆F,G.Nonempty ∧
      ((Y.filter fun y=>y∈renProjectionBad G π θ L).card:ℝ)≤β*Y.card) :
    ((Y.filter fun y=>y∈renProjectionBad T π a L').card:ℝ)≤(β/γ)*Y.card := by
  let μ : Measure ℤ := Measure.count.restrict (Y:Set ℤ)
  have hh := renProjection_exhaustion T hT π (fun t=>measurable_of_countable _) μ
    (ENNReal.ofReal (β*Y.card)) hγ hθ hslack L L' hLL (by
      intro F hF hFsize
      obtain ⟨G,hG,hGn,hBad⟩ := hweak F hF hFsize
      refine ⟨G,hG,hGn,?_⟩
      rw [show μ (renProjectionBad G π θ L)=_ from renProjectionBad_count_restrict Y G π θ L]
      exact ENNReal.ofReal_le_ofReal hBad)
  rw [show μ (renProjectionBad T π a L')=_ from renProjectionBad_count_restrict Y T π a L',
    ←ENNReal.ofReal_div_of_pos hγ] at hh
  have h := (ENNReal.ofReal_le_ofReal_iff (by positivity : 0≤β*(Y.card:ℝ)/γ)).mp hh
  exact h.trans_eq (by ring)

end
end Falconer
