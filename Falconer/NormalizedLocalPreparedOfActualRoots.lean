import Falconer.ActualPositiveCoordinateRootPairRelation
import Falconer.NormalizedLocalPreparedShell
open Set MeasureTheory Metric
open scoped ENNReal
namespace Falconer
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]
variable {d : ℕ}
/-- The actual local root-shell provider, valid for normalized original
probabilities in a genuine small compact pair, solves the required
normalized local shell contract for every arbitrary positive original
off-diagonal relation. -/
theorem normalized_local_prepared_shell_of_actual_positive_roots
    (coord : E≃L[ℝ] (Fin d→ℝ)) (μ ν : Measure E) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (s : ℝ) (hFμ : FrostmanBound μ s) (hFν : FrostmanBound ν s)
    (o : E) (δ : ℝ) (hδ : 0<δ)
    (distLaw : E×E→ℝ)
    (R : Set (E×E)) (hR : MeasurableSet R) (hpos : 0<(μ.prod ν) R)
    (hsub : R⊆{p | p.1∈ball o δ ∧ p.2∈ball o δ ∧ p.1≠p.2})
    (hLocal : ∀ (C D : FrostmanCube d) (P Z A B : Set E),
      IsCompact P → IsCompact Z → Convex ℝ P → Convex ℝ Z → Disjoint P Z →
      P⊆closedBall o δ → Z⊆closedBall o δ →
      (∀ x∈C.carrier,coord.symm x∈P) → (∀ y∈D.carrier,coord.symm y∈Z) →
      MeasurableSet A → MeasurableSet B → 0<μ A → 0<ν B →
      let μ' := (μ A)⁻¹ • μ.restrict A
      let ν' := (ν B)⁻¹ • ν.restrict B
      IsProbabilityMeasure μ' → IsProbabilityMeasure ν' → μ' Pᶜ=0 → ν' Zᶜ=0 →
      (μ'.map coord) C.carrier=1 → (ν'.map coord) D.carrier=1 →
      FrostmanBound μ' s → FrostmanBound ν' s → 0 < (μ'.prod ν') R →
      ActualPositivePreparedShell (μ'.prod ν') distLaw R) :
    NormalizedLocalPreparedShell μ ν distLaw R := by
  obtain ⟨C,D,P,Z,A,B,hPc,hZc,hPv,hZv,hdis,hPo,hZo,hRoot,hRoot',hAm,hBm,hApos,hBpos,
    hμ'p,hν'p,hμ'P,hν'Z,hμ'C,hν'D,hμ'F,hν'F,hpos'⟩ :=
      exists_positive_coordinate_root_pair_relation coord μ ν s hFμ hFν o δ hδ R hR hpos hsub
  exact ⟨A,B,hAm,hBm,hApos,hBpos,hLocal C D P Z A B hPc hZc hPv hZv hdis hPo hZo hRoot hRoot' hAm hBm hApos hBpos
    hμ'p hν'p hμ'P hν'Z hμ'C hν'D hμ'F hν'F hpos'⟩
end
end Falconer
