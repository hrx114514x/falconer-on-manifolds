import Falconer.ActualNamedFarRaw
import Falconer.ActualFarCellEnergySum

open Set MeasureTheory Metric
open scoped ENNReal ContDiff BigOperators ComplexConjugate
namespace Falconer
noncomputable section
open Classical
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {d : ℕ}

/-- The actual finite set of far fine-grid quadruple labels. -/
def actualNamedFarFineQuads (b : OrthonormalBasis (Fin d) ℝ E)
    (o₁ o₂ : E) (h : ℝ) (k : ℕ) (s₁ s₂ : Finset (Fin d→ℤ)) : Finset (FarCoarseQuad d) :=
  ((s₁×ˢs₂)×ˢ(s₁×ˢs₂)).filter (fun z=>¬nearShellAdj b o₁ o₂ h k z.1 z.2)

theorem actualNamedFarFineQuads_sum {H : Type*} [AddCommMonoid H]
    (b : OrthonormalBasis (Fin d) ℝ E) (o₁ o₂ : E) (h : ℝ) (k : ℕ)
    (s₁ s₂ : Finset (Fin d→ℤ)) (f : FarCoarseQuad d→H) :
    (∑ i∈s₁×ˢs₂,∑ j∈(s₁×ˢs₂).filter (fun j=>¬nearShellAdj b o₁ o₂ h k i j),f (i,j)) =
      ∑ z∈actualNamedFarFineQuads b o₁ o₂ h k s₁ s₂,f z := by
  unfold actualNamedFarFineQuads
  simp only [Finset.sum_filter,Finset.sum_product]

/-- Exactly cancel the temporary child-model divisor m in the literal
named far term. The only remaining positive normalizer is the
original parent model mass squared, as needed for the far payment. -/
theorem shellNamedFar_model_cancel {S : Set E} (hS : MeasurableSet S)
    (F G : E≃ᵐ E) (μ ν : Measure E) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (X Y : Set E) {Ψ : ℝ×(E×E)→ℝ} {U : Set (ℝ×(E×E))}
    (hU : IsOpen U) (hΨ : ContDiffOn ℝ ∞ Ψ U) (a R P m M₁ M₂ : ℝ) (hm : 0 < m)
    (hM₁ : 0 < M₁) (hM₂ : 0 < M₂)
    (hdom : ∀ w∈sphere (0:E) 1, ∀ x∈S,(a,(w,x))∈U)
    (b₁ b₂ : E×E→ℂ) (hb₁ : Measurable b₁) (hb₂ : Measurable b₂)
    (hB₁ : ∀ x (w : DirectionSphere E), ‖b₁ (x,w)‖≤1)
    (hB₂ : ∀ x (w : DirectionSphere E), ‖b₂ (x,w)‖≤1)
    [IsFiniteMeasure ((volume : Measure E).toSphere)]
    (b : OrthonormalBasis (Fin d) ℝ E) (o₁ o₂ : E) (h : ℝ) (k : ℕ)
    (s₁ s₂ : Finset (Fin d→ℤ)) :
    let α := ((volume : Measure E).toSphere).prod ((volume : Measure E).toSphere)
    let C := fun (i : NearShellGridPair d) z => actualGraphChild Ψ a R
      (shellGraphCellMeasure S F μ (nearShellCell b o₁ h X i.1))
      (shellGraphCellMeasure S G ν (nearShellCell b o₂ h Y i.2))
      (shellGraphCellSymbol S F b₁) (shellGraphCellSymbol S G b₂) z/(m:ℂ)
    (R/P)^d*(m/(M₁*M₂))^2*‖∫ z,farShellTerm b o₁ o₂ h k s₁ s₂ (fun i=>C i z)
      ∂actualGraphParameterMeasure α‖ =
      ((R/P)^d/(M₁*M₂)^2)*
      ‖∑ z∈actualNamedFarFineQuads b o₁ o₂ h k s₁ s₂,
        shellNamedFarRawEdge S F G μ ν X Y Ψ a R b₁ b₂ b o₁ o₂ h z.1 z.2‖ := by
  dsimp only
  rw [shellNamedFar_eq_raw_edges hS F G μ ν X Y hU hΨ a R m hm hdom b₁ b₂ hb₁ hb₂ hB₁ hB₂ b o₁ o₂ h k s₁ s₂,
    actualNamedFarFineQuads_sum b o₁ o₂ h k s₁ s₂
      (fun z=>shellNamedFarRawEdge S F G μ ν X Y Ψ a R b₁ b₂ b o₁ o₂ h z.1 z.2),
    norm_div,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hm]
  have he : (m/(M₁*M₂))^2/m^2 = 1/(M₁*M₂)^2 := by
    field_simp [hm.ne',hM₁.ne',hM₂.ne'] <;> ring
  calc
    _ = (R/P)^d*((m/(M₁*M₂))^2/m^2)*‖∑ z∈actualNamedFarFineQuads b o₁ o₂ h k s₁ s₂,
      shellNamedFarRawEdge S F G μ ν X Y Ψ a R b₁ b₂ b o₁ o₂ h z.1 z.2‖ := by ring
    _ = _ := by rw [he]; ring

end
end Falconer
