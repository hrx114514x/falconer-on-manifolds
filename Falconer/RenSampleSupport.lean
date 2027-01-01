import Falconer.RenSamplingMoment

/-! Actual product sample support, measurable occupancy events, and conditional law. -/
open Set MeasureTheory
open scoped ENNReal BigOperators
namespace Falconer
noncomputable section

theorem renSampleOccupancy_measurableSet_ge {X : Type*} [MeasurableSpace X]
    {n T : ℕ} {S : Set X} (hS : MeasurableSet S) :
    MeasurableSet {x : Fin n → X | T ≤ renSampleOccupancy S x} := by
  have hset : {x : Fin n → X | T ≤ renSampleOccupancy S x} =
      {x | (T : ℝ≥0∞) ≤ renSampleMoment 1 S x} := by
    ext x
    simp [renSampleMoment_count, Nat.descFactorial_one]
  rw [hset]
  exact measurableSet_le measurable_const (renSampleMoment_measurable hS)

theorem renSample_allSupport_mass {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] (n : ℕ) {S : Set X}
    (hm : μ S = 1) :
    Measure.pi (fun _ : Fin n => μ) {x | ∀ i, x i ∈ S} = 1 := by
  have hset : {x : Fin n → X | ∀ i, x i ∈ S} = Set.univ.pi (fun _ => S) := by
    ext x; simp
  rw [hset, Measure.pi_pi]
  simp [hm]

theorem renSample_coordinate_measure {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] {n : ℕ} (i : Fin n) (S : Set X) :
    Measure.pi (fun _ : Fin n => μ) {x | x i ∈ S} = μ S := by
  classical
  have hset : {x : Fin n → X | x i ∈ S} = Set.univ.pi (Function.update (fun _ => Set.univ) i S) := by
    ext x
    simp only [Set.mem_setOf_eq, Set.mem_pi, Set.mem_univ, true_implies]
    constructor
    · intro hx j
      by_cases h : j = i
      · subst j; simpa
      · simp [Function.update_of_ne h]
    · intro hx
      simpa using hx i
  rw [hset, Measure.pi_pi]
  have heq : (fun j => μ (Function.update (fun _ : Fin n => Set.univ) i S j)) =
      Function.update (fun _ => 1) i (μ S) := by
    funext j
    by_cases h : j = i
    · subst j; simp
    · simp [Function.update_of_ne h]
  rw [heq]
  rw [Finset.prod_update_of_mem (Finset.mem_univ i)]
  simp

theorem renSample_coordinate_map {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] {n : ℕ} (i : Fin n) :
    Measure.map (fun x : Fin n → X => x i) (Measure.pi (fun _ : Fin n => μ)) = μ := by
  ext S hS
  rw [Measure.map_apply (measurable_pi_apply i) hS]
  exact renSample_coordinate_measure μ i S

theorem renSample_supported_good {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] (n : ℕ) {S : Set X}
    (hm : μ S = 1) {B : Set (Fin n → X)}
    (hb : Measure.pi (fun _ : Fin n => μ) B < 1) :
    ∃ x : Fin n → X, (∀ i, x i ∈ S) ∧ x ∉ B := by
  by_contra! h
  have hsub : {x : Fin n → X | ∀ i, x i ∈ S} ⊆ B := fun x hx => h x hx
  have hle := measure_mono (μ := Measure.pi (fun _ : Fin n => μ)) hsub
  rw [renSample_allSupport_mass μ n hm] at hle
  exact (not_le_of_gt hb) hle

def renConditionalLaw {X : Type*} [MeasurableSpace X] (μ : Measure X) (S : Set X) :=
  (μ S)⁻¹ • μ.restrict S

theorem renConditionalLaw_probability {X : Type*} [MeasurableSpace X]
    (μ : Measure X) {S : Set X} (hp : μ S ≠ 0) (hf : μ S ≠ ⊤) :
    IsProbabilityMeasure (renConditionalLaw μ S) := by
  constructor
  rw [renConditionalLaw, Measure.smul_apply, Measure.restrict_apply MeasurableSet.univ]
  simp [ENNReal.inv_mul_cancel hp hf]

theorem renConditionalLaw_full {X : Type*} [MeasurableSpace X]
    (μ : Measure X) {S : Set X} (hS : MeasurableSet S)
    (hp : μ S ≠ 0) (hf : μ S ≠ ⊤) :
    renConditionalLaw μ S S = 1 := by
  rw [renConditionalLaw, Measure.smul_apply, Measure.restrict_apply hS]
  simp [ENNReal.inv_mul_cancel hp hf]

theorem renConditionalLaw_mass_le {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (S A : Set X) :
    renConditionalLaw μ S A ≤ (μ S)⁻¹ * μ A := by
  rw [renConditionalLaw, Measure.smul_apply]
  exact mul_le_mul_left' (Measure.restrict_apply_le S A) _

end
end Falconer
