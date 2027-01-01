import Falconer.ActualPositivePreparedVariableWeightedMask
import Falconer.PlateAmbientFamily
import Falconer.RadialActualBootstrap
import Falconer.Frostman
open Set Metric MeasureTheory
open scoped ENNReal symmDiff
namespace Falconer
namespace FrostmanCube
noncomputable section
variable {d : ℕ} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
/-- The exact analytical odd masked-shell estimate for any literal
local normalization of the given original pair. Every tested set,
rectangle, tail and cap is supplied by the genuine plate construction. -/
def ActualOddNormalizedRootMaskInput
    (coord : E≃L[ℝ] (Fin d→ℝ)) (μ ν : Measure E)
    (Log : E×E→E) (rel : Set (E×E)) (k : ℕ)
    (r rectBudget s τ σ : ℝ) (nθ : ℕ)
    (Dlaw : E×E→ℝ) (w : E→E→E) : Prop :=
    ∀ (C D : FrostmanCube d) (P Z A B : Set E),
        IsCompact P → IsCompact Z → Convex ℝ P → Convex ℝ Z → Disjoint P Z →
        P⊆closedBall (0:E) r → Z⊆closedBall (0:E) r →
        (∀ x∈C.carrier,coord.symm x∈P) → (∀ y∈D.carrier,coord.symm y∈Z) →
        MeasurableSet A → MeasurableSet B → 0<μ A → 0<ν B →
        let μ' := (μ A)⁻¹ • μ.restrict A
        let ν' := (ν B)⁻¹ • ν.restrict B
        IsProbabilityMeasure μ' → IsProbabilityMeasure ν' → μ' Pᶜ=0 → ν' Zᶜ=0 →
        (μ'.map coord) C.carrier=1 → (ν'.map coord) D.carrier=1 →
        FrostmanBound μ' s → FrostmanBound ν' s → 0 < (μ'.prod ν') rel →
        ∀ omegaVal b : ℝ, 0<omegaVal → omegaVal≤1 → 0<b → (d:ℝ)*omegaVal<rectBudget →
        ∀ Fam : PlateAmbientFamily C D coord μ' ν' Log rel k omegaVal b,
        ∀ (I : ℕ→Finset (PlateAddr d)) (X Y : ℕ→PlateAddr d→Set E),
          (∀ N,(I N).card≤((2:ℝ)^N)^rectBudget) →
          (∀ N i,i∈I N→MeasurableSet (X N i) ∧ MeasurableSet (Y N i)) →
          (∀ N i,i∈I N→∀ j,j∈I N→i≠j→Disjoint (X N i×ˢY N i) (X N j×ˢY N j)) →
          (∀ N,Fam.ΓN N=⋃ i∈I N,X N i×ˢY N i) →
        ∀ Gs : ℕ→Set (E×E),
          (∀ N,MeasurableSet (Gs N) ∧ Gs N⊆Fam.ΓN N) →
          (∃ e:ℝ,0<e ∧ ∃ K≥(0:ℝ),∀ N,
            (μ'.prod ν') (Fam.Γ∆Fam.ΓN N)+(μ'.prod ν') (Fam.ΓN N\Gs N)≤ENNReal.ofReal (K*((2:ℝ)^N)^(-e)) ∧
            radialCapEstimate (radialOriginalPinTest μ' ν'
              w
              (fun y x=>w x y)) (Gs N) τ σ N) →
          ActualVariablePreparedMaskShell (μ'.prod ν') Dlaw nθ Fam.ΓN Gs
theorem actualOddNormalizedRootMaskInput_mono
    (coord : E≃L[ℝ] (Fin d→ℝ)) (μ ν : Measure E)
    (Log : E×E→E) (rel : Set (E×E)) (k : ℕ) {r r' : ℝ}
    (rectBudget s τ σ : ℝ) (nθ : ℕ) (Dlaw : E×E→ℝ) (w : E→E→E)
    (hr : r'≤r) (h : ActualOddNormalizedRootMaskInput coord μ ν Log rel k r rectBudget s τ σ nθ Dlaw w) :
    ActualOddNormalizedRootMaskInput coord μ ν Log rel k r' rectBudget s τ σ nθ Dlaw w := by
  intro C D P Z A B hP hZ hcP hcZ hdis hPr hZr
  exact h C D P Z A B hP hZ hcP hcZ hdis (hPr.trans (closedBall_subset_closedBall hr)) (hZr.trans (closedBall_subset_closedBall hr))
end
end FrostmanCube
end Falconer
