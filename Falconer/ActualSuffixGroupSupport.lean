import Falconer.ActualSuffixOriginalState

open Set MeasureTheory
open scoped ENNReal BigOperators
namespace Falconer
noncomputable section

/-- A group of original full products has bounded coarse distance-bin
support as soon as each actual distance is within L coarse units of its
witness distance and that witness has the designated coarse bin. -/
theorem suffix_actual_group_support
    {X Y I J : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [Fintype I] [DecidableEq J]
    (μ : Measure X) (ν : Measure Y) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (D : X×Y → ℝ) (hD : Measurable D)
    (A : I → Set X) (B : I → Set Y)
    (hA : ∀i, MeasurableSet (A i)) (hB : ∀i, MeasurableSet (B i))
    (g : I → J) (ι : J ↪ ℤ) (x₀ : I → X) (y₀ : I → Y)
    (e L : ℝ) (he : 0<e) (r : ℕ) (hr : L+1≤(r:ℝ)-1)
    (hbin : ∀ i, |D (x₀ i,y₀ i)/e-(ι (g i):ℝ)|≤1)
    (hclose : ∀ i, ∀ x∈A i, ∀ y∈B i, |D (x,y)-D (x₀ i,y₀ i)|≤L*e) :
    ∀ j, ∀ᵐ s ∂(∑ i∈Finset.univ.filter (fun i => g i=j),
      ((μ.restrict (A i)).prod (ν.restrict (B i))).map D),
      |s/e-(ι j:ℝ)|≤(r:ℝ)-1 := by
  classical
  intro j
  let law (i:I) := ((μ.restrict (A i)).prod (ν.restrict (B i))).map D
  have H : ∀ i, g i=j → ∀ᵐ s ∂law i, |s/e-(ι j:ℝ)|≤(r:ℝ)-1 := by
    intro i hi
    dsimp [law]
    rw [Measure.prod_restrict]
    apply (ae_map_iff hD.aemeasurable
      (measurableSet_le ((measurable_id.div_const e).sub_const _).abs measurable_const)).2
    filter_upwards [ae_restrict_mem ((hA i).prod (hB i))] with xy hxy
    change |D xy/e-(ι j:ℝ)|≤(r:ℝ)-1
    have h' := hclose i xy.1 hxy.1 xy.2 hxy.2
    have hdiv : |D xy/e-D (x₀ i,y₀ i)/e|≤L := by
      rw [← sub_div,abs_div,abs_of_pos he]
      exact (div_le_iff₀ he).2 h'
    have hbin' := hbin i
    rw [hi] at hbin'
    calc
      _ = |(D xy/e-D (x₀ i,y₀ i)/e)+(D (x₀ i,y₀ i)/e-(ι j:ℝ))| := by congr 1; ring
      _ ≤ |D xy/e-D (x₀ i,y₀ i)/e|+|D (x₀ i,y₀ i)/e-(ι j:ℝ)| := abs_add_le ..
      _ ≤ L+1 := add_le_add hdiv hbin'
      _ ≤ _ := hr
  let S := Finset.univ.filter (fun i => g i=j)
  have H' : ∀ T : Finset I, T⊆S → ∀ᵐ s ∂(∑ i∈T,law i), |s/e-(ι j:ℝ)|≤(r:ℝ)-1 := by
    intro T
    induction T using Finset.induction_on with
    | empty => intro _; simp
    | insert i T hi ih =>
      intro hT
      rw [Finset.sum_insert hi,ae_add_measure_iff]
      exact ⟨H i (Finset.mem_filter.mp (hT (Finset.mem_insert_self i T))).2,
        ih (fun a ha => hT (Finset.mem_insert_of_mem ha))⟩
  exact H' S (fun _ h => h)
end
end Falconer
