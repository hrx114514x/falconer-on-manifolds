import Falconer.RenSliceActualOverlap
import Falconer.RenScalarLiGrowthHook

namespace Falconer
noncomputable section
open MeasureTheory Set Finset
open scoped ENNReal BigOperators
open Classical
set_option maxHeartbeats 2000000
variable {ω : Type*} [Fintype ω] [MeasurableSpace ω] [MeasurableSingletonClass ω]

def renFiniteIndexLaw (w : ω→ℝ) : Measure ω :=
  Measure.sum (fun i=>ENNReal.ofReal (w i) • Measure.dirac i)

theorem renFiniteIndexLaw_apply (w : ω→ℝ) (S : Set ω) (hS : MeasurableSet S) :
    renFiniteIndexLaw w S = ∑i,if i∈S then ENNReal.ofReal (w i) else 0 := by
  unfold renFiniteIndexLaw
  rw [Measure.sum_apply _ hS,tsum_fintype]
  apply Finset.sum_congr rfl
  intro i _
  rw [Measure.smul_apply,Measure.dirac_apply' _ hS]
  by_cases H : i∈S <;> simp [Set.indicator_of_mem,Set.indicator_of_not_mem,H,smul_eq_mul]

theorem renFiniteIndexLaw_probability (w : ω→ℝ) (hw : ∀i,0≤w i) (ht : ∑i,w i=1) :
    IsProbabilityMeasure (renFiniteIndexLaw w) := by
  constructor
  rw [renFiniteIndexLaw_apply _ _ MeasurableSet.univ]
  simp only [Set.mem_univ,if_true,←ENNReal.ofReal_sum_of_nonneg (fun i _=>hw i),ht,ENNReal.ofReal_one]

theorem renFiniteIndexLaw_real (w : ω→ℝ) (hw : ∀i,0≤w i)
    (S : Set ω) (hS : MeasurableSet S) :
    (renFiniteIndexLaw w).real S = ∑i,if i∈S then w i else 0 := by
  unfold Measure.real
  rw [renFiniteIndexLaw_apply _ _ hS]
  have H : (∑i,if i∈S then ENNReal.ofReal (w i) else 0) =
      ENNReal.ofReal (∑i,if i∈S then w i else 0) := by
    rw [ENNReal.ofReal_sum_of_nonneg]
    · apply Finset.sum_congr rfl
      intro i _
      split <;> simp
    · intro i _
      split
      · exact hw _
      · exact le_rfl
  rw [H,ENNReal.toReal_ofReal]
  exact Finset.sum_nonneg fun i _=>by split; exact hw i; exact le_rfl

/-- Exact restricted normalization on original good multiplier labels.
The original mass cutoff, not a fictitious uniform sample, is preserved. -/
theorem renFiniteIndexLaw_restrict {S : Finset ω} (w : ω→ℝ) (hw : ∀i,0≤w i)
    (hM : 0<∑i∈S,w i) :
    ∃ v : ↥S→ℝ, (∀i,0≤v i) ∧ (∑i,v i=1) ∧
      ∀ T : Set ↥S, MeasurableSet T →
        (renFiniteIndexLaw v).real T*(∑i∈S,w i)=
          ∑i : ↥S,if i∈T then w i else 0 := by
  let M := ∑i∈S,w i
  let v := fun i : ↥S=>w i/M
  have hv : ∀i,0≤v i := fun i=>div_nonneg (hw _) hM.le
  have hsum : ∑i,v i=1 := by
    unfold v
    rw [←Finset.sum_div]
    change (∑i∈S.attach,w (i:ω))/M=1
    rw [Finset.sum_attach,div_self hM.ne']
  refine ⟨v,hv,hsum,?_⟩
  intro T hT
  rw [renFiniteIndexLaw_real v hv T hT,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  by_cases H : i∈T
  · simp only [if_pos H]
    change w i/M*M=w i
    exact div_mul_cancel₀ _ hM.ne'
  · simp [H]

end
end Falconer
