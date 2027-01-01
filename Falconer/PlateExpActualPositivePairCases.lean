import Falconer.PlateExpActualDecomposition
import Falconer.PlateExpActualPatch
open Set MeasureTheory Filter Function
open scoped ENNReal
namespace Falconer
noncomputable section
/-- For an arbitrary positive original pair relation, the rank-k
decomposition cannot lose its positivity: either the literal
diffuse/diffuse restriction of that relation has positive mass or
one original charged component makes a positive pair with the
other original factor. -/
theorem plateExpRank_positive_pair_cases
    {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]
    (μ ν : Measure E) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (Exp : E×E→E) (S : Set (E×E)) (hS : IsOpen S) (hExp : ContinuousOn Exp S)
    (k : ℕ) (R : Set (E×E)) (hR : MeasurableSet R) (hpos : 0<(μ.prod ν) R) :
    ∃ P Q : ℕ→Set E,
      (∀ n,P n∈plateExpRankFamily Exp S k ∨ P n=∅) ∧
      (∀ n,Q n∈plateExpRankFamily Exp S k ∨ Q n=∅) ∧
      (∀ n,MeasurableSet (P n)) ∧ (∀ n,MeasurableSet (Q n)) ∧
      let μ₀ := μ.restrict (⋃ n,P n)ᶜ
      let ν₀ := ν.restrict (⋃ n,Q n)ᶜ
      (∀ (x : E) (H : Submodule ℝ E),Module.finrank ℝ H=k → μ₀ ((fun v=>Exp (x,v)) '' ({v | (x,v)∈S}∩H))=0) ∧
      (∀ (x : E) (H : Submodule ℝ E),Module.finrank ℝ H=k → ν₀ ((fun v=>Exp (x,v)) '' ({v | (x,v)∈S}∩H))=0) ∧
      (0<(μ₀.prod ν₀) R ∨
        (∃ n, P n∈plateExpRankFamily Exp S k ∧ 0<((μ.restrict (disjointed P n)).prod ν₀) R) ∨
        (∃ n, Q n∈plateExpRankFamily Exp S k ∧ 0<(μ₀.prod (ν.restrict (disjointed Q n))) R) ∨
        (∃ i j,P i∈plateExpRankFamily Exp S k ∧ Q j∈plateExpRankFamily Exp S k ∧
          0<((μ.restrict (disjointed P i)).prod (ν.restrict (disjointed Q j))) R)) := by
  obtain ⟨P,hP,hPm,hPd,hPpair,hPdiff,hμ⟩ := plateExpRank_measure_decomposition μ Exp S hS hExp k
  obtain ⟨Q,hQ,hQm,hQd,hQpair,hQdiff,hν⟩ := plateExpRank_measure_decomposition ν Exp S hS hExp k
  refine ⟨P,Q,hP,hQ,hPm,hQm,hPdiff,hQdiff,?_⟩
  let μ₀ := μ.restrict (⋃ n,P n)ᶜ
  let ν₀ := ν.restrict (⋃ n,Q n)ᶜ
  let μp := fun n=>μ.restrict (disjointed P n)
  let νp := fun n=>ν.restrict (disjointed Q n)
  have hμe : μ=μ₀+Measure.sum μp := hμ
  have hνe : ν=ν₀+Measure.sum νp := hν
  by_contra! h
  obtain ⟨h00,h10,h01,h11⟩ := h
  have h00' : (μ₀.prod ν₀) R=0 := nonpos_iff_eq_zero.mp h00
  have h10' (i:ℕ) : ((μp i).prod ν₀) R=0 := by
    rcases hP i with hi|hi
    · exact nonpos_iff_eq_zero.mp (h10 i hi)
    · have hEmpty : disjointed P i=∅ := subset_empty_iff.mp (hi ▸ hPd i)
      simp [μp,hEmpty,Measure.zero_prod]
  have h01' (j:ℕ) : (μ₀.prod (νp j)) R=0 := by
    rcases hQ j with hj|hj
    · exact nonpos_iff_eq_zero.mp (h01 j hj)
    · have hEmpty : disjointed Q j=∅ := subset_empty_iff.mp (hj ▸ hQd j)
      simp [νp,hEmpty,Measure.prod_zero]
  have h11' (i j:ℕ) : ((μp i).prod (νp j)) R=0 := by
    rcases hP i with hi|hi
    · rcases hQ j with hj|hj
      · exact nonpos_iff_eq_zero.mp (h11 i j hi hj)
      · have hEmpty : disjointed Q j=∅ := subset_empty_iff.mp (hj ▸ hQd j)
        simp [νp,hEmpty,Measure.prod_zero]
    · have hEmpty : disjointed P i=∅ := subset_empty_iff.mp (hi ▸ hPd i)
      simp [μp,hEmpty,Measure.zero_prod]
  rw [hμe,hνe, Measure.prod_add, Measure.add_prod,
     Measure.add_prod, Measure.prod_sum_right, Measure.prod_sum_left, Measure.prod_sum] at hpos
  simp only [Measure.add_apply,Measure.sum_apply _ hR,h00',h10',h01',h11',tsum_zero,add_zero,lt_self_iff_false] at hpos
end
end Falconer
