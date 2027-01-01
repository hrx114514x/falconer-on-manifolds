import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Tactic

/-! Finite product sampling: ordered distinct label moments. Distinct labels, not
distinct sampled values, provide the independence. -/
open Set MeasureTheory
open scoped ENNReal BigOperators
namespace Falconer
noncomputable section

def renSampleCylinder {X : Type*} {n J : ℕ} (S : Set X) (e : Fin J ↪ Fin n) :
    Set (Fin n → X) := by
  classical
  exact Set.univ.pi (fun i => if i ∈ Set.range e then S else Set.univ)

theorem renSampleCylinder_measurable {X : Type*} [MeasurableSpace X]
    {n J : ℕ} {S : Set X} (hS : MeasurableSet S) (e : Fin J ↪ Fin n) :
    MeasurableSet (renSampleCylinder S e) := by
  classical
  apply MeasurableSet.univ_pi
  intro i
  split_ifs <;> simp [hS]

theorem renSampleCylinder_mem {X : Type*} {n J : ℕ} {S : Set X}
    (e : Fin J ↪ Fin n) (x : Fin n → X) :
    x ∈ renSampleCylinder S e ↔ ∀ j, x (e j) ∈ S := by
  classical
  simp only [renSampleCylinder, Set.mem_pi, Set.mem_univ, true_implies]
  constructor
  · intro h j
    simpa using h (e j)
  · intro h i
    by_cases hi : i ∈ Set.range e
    · obtain ⟨j, rfl⟩ := hi
      simpa using h j
    · simp [hi]

theorem renSampleCylinder_mass {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] {n J : ℕ} (S : Set X)
    (e : Fin J ↪ Fin n) :
    Measure.pi (fun _ : Fin n => μ) (renSampleCylinder S e) = (μ S)^J := by
  classical
  rw [renSampleCylinder, Measure.pi_pi]
  simp only [apply_ite μ, measure_univ]
  rw [← Finset.prod_filter]
  rw [Finset.prod_const, ← Fintype.card_subtype]
  rw [Fintype.card_range, Fintype.card_fin]

def renSampleMoment {X : Type*} {n : ℕ} (J : ℕ) (S : Set X) (x : Fin n → X) :
    ℝ≥0∞ := by
  classical
  exact ∑ e : Fin J ↪ Fin n, (renSampleCylinder S e).indicator (fun _ => 1) x

theorem renSampleMoment_measurable {X : Type*} [MeasurableSpace X]
    {n J : ℕ} {S : Set X} (hS : MeasurableSet S) :
    Measurable (renSampleMoment (n:=n) J S) := by
  classical
  exact Finset.measurable_sum _ (fun e _ => measurable_const.indicator
    (renSampleCylinder_measurable hS e))

theorem renSampleMoment_integral {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] {n J : ℕ} {S : Set X}
    (hS : MeasurableSet S) :
    ∫⁻ x, renSampleMoment (n:=n) J S x ∂Measure.pi (fun _ : Fin n => μ)
      = (n.descFactorial J : ℝ≥0∞) * (μ S)^J := by
  classical
  unfold renSampleMoment
  rw [lintegral_finset_sum]
  · simp [lintegral_indicator_const, renSampleCylinder_measurable hS,
      renSampleCylinder_mass, nsmul_eq_mul]
  · intro e _
    exact measurable_const.indicator (renSampleCylinder_measurable hS e)

theorem renSampleMoment_integral_le {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] {n J : ℕ} {S : Set X}
    (hS : MeasurableSet S) :
    ∫⁻ x, renSampleMoment (n:=n) J S x ∂Measure.pi (fun _ : Fin n => μ)
      ≤ ((n : ℝ≥0∞) * μ S)^J := by
  rw [renSampleMoment_integral μ hS, mul_pow]
  gcongr
  exact_mod_cast Nat.descFactorial_le_pow n J

def renSampleOccupancy {X : Type*} {n : ℕ} (S : Set X) (x : Fin n → X) : ℕ := by
  classical
  exact Fintype.card { i : Fin n // x i ∈ S }


theorem renSampleMoment_count {X : Type*} {n J : ℕ} (S : Set X) (x : Fin n → X) :
    renSampleMoment J S x = ((renSampleOccupancy S x).descFactorial J : ℝ≥0∞) := by
  classical
  let E : { e : Fin J ↪ Fin n // ∀ j, x (e j) ∈ S } ≃
      (Fin J ↪ {i : Fin n // x i ∈ S}) :=
    { toFun := fun e => ⟨fun j => ⟨e.val j, e.property j⟩,
          fun _ _ h => e.val.injective (congrArg Subtype.val h)⟩
      invFun := fun e => ⟨⟨fun j => (e j).val, fun _ _ h => e.injective (Subtype.ext h)⟩,
          fun j => (e j).property⟩
      left_inv := by intro e; apply Subtype.ext; ext j; rfl
      right_inv := by intro e; ext j; rfl }
  unfold renSampleMoment
  simp only [Set.indicator_apply, renSampleCylinder_mem]
  rw [← Finset.sum_filter]
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one, ← Fintype.card_subtype]
  rw [Fintype.card_congr E, Fintype.card_embedding_eq, Fintype.card_fin]
  rfl

theorem renSampleMoment_threshold {X : Type*} {n J T : ℕ} (S : Set X) (x : Fin n → X)
    (hT : 2*J ≤ T) (hx : T ≤ renSampleOccupancy S x) :
    (((T+1)/2 : ℕ) : ℝ≥0∞)^J ≤ renSampleMoment J S x := by
  rw [renSampleMoment_count]
  exact_mod_cast (calc
    ((T+1)/2)^J ≤ (renSampleOccupancy S x + 1 - J)^J := by
      apply Nat.pow_le_pow_left
      omega
    _ ≤ (renSampleOccupancy S x).descFactorial J :=
      Nat.pow_sub_le_descFactorial _ _)

theorem renSampleOccupancy_tail {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] {n J T : ℕ} {S : Set X}
    (hS : MeasurableSet S) (hT : 2*J ≤ T) :
    ((((T+1)/2 : ℕ) : ℝ≥0∞)^J) *
      Measure.pi (fun _ : Fin n => μ) {x | T ≤ renSampleOccupancy S x} ≤
        ((n : ℝ≥0∞) * μ S)^J := by
  calc
    _ ≤ ((((T+1)/2 : ℕ) : ℝ≥0∞)^J) *
      Measure.pi (fun _ : Fin n => μ) {x | (((T+1)/2 : ℕ) : ℝ≥0∞)^J ≤ renSampleMoment J S x} :=
        mul_le_mul_left' (measure_mono (fun x hx => renSampleMoment_threshold S x hT hx)) _
    _ ≤ ∫⁻ x, renSampleMoment (n:=n) J S x ∂Measure.pi (fun _ : Fin n => μ) :=
      mul_meas_ge_le_lintegral (renSampleMoment_measurable hS) _
    _ ≤ _ := renSampleMoment_integral_le μ hS


/-- Divide the weighted tail by the nonzero finite threshold. -/
theorem renSampleOccupancy_tail_ratio {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] {n J T : ℕ} {S : Set X}
    (hS : MeasurableSet S) (hT : 2*J ≤ T) (hpos : 0 < T) :
    Measure.pi (fun _ : Fin n => μ) {x | T ≤ renSampleOccupancy S x} ≤
      (((n : ℝ≥0∞) * μ S)^J) / ((((T+1)/2 : ℕ) : ℝ≥0∞)^J) := by
  have hne : ((((T+1)/2 : ℕ) : ℝ≥0∞)) ≠ 0 := by norm_cast; omega
  apply (ENNReal.le_div_iff_mul_le (Or.inl (pow_ne_zero _ hne)) (Or.inl (by simp))).2
  rw [mul_comm]
  exact renSampleOccupancy_tail μ hS hT

/-- Simultaneous finite test budget, with the same product experiment for all tests. -/
theorem renSampleOccupancy_union {X I : Type*} [MeasurableSpace X] [Fintype I]
    (μ : Measure X) [IsProbabilityMeasure μ] {n J : ℕ}
    (S : I → Set X) (T : I → ℕ) (b : I → ℝ≥0∞)
    (hS : ∀ i, MeasurableSet (S i)) (hT : ∀ i, 2*J ≤ T i)
    (hbudget : ∀ i, ((n : ℝ≥0∞) * μ (S i))^J ≤
      ((((T i+1)/2 : ℕ) : ℝ≥0∞)^J) * b i)
    (hpos : ∀ i, 0 < T i) :
    Measure.pi (fun _ : Fin n => μ)
      {x | ∃ i, T i ≤ renSampleOccupancy (S i) x} ≤ ∑ i, b i := by
  classical
  have hset : {x : Fin n → X | ∃ i, T i ≤ renSampleOccupancy (S i) x} =
      ⋃ i, {x | T i ≤ renSampleOccupancy (S i) x} := by ext; simp
  rw [hset]
  apply (measure_iUnion_fintype_le _ _).trans
  apply Finset.sum_le_sum
  intro i _
  have hmul := (renSampleOccupancy_tail μ (hS i) (hT i)).trans (hbudget i)
  have hc : (((T i+1)/2 : ℕ) : ℝ≥0∞) ≠ 0 := by
    norm_cast
    have := hpos i
    omega
  have ht : (((((T i+1)/2 : ℕ) : ℝ≥0∞))^J) ≠ ⊤ := by simp
  exact (ENNReal.mul_le_mul_left (pow_ne_zero _ hc) ht).mp hmul


/-- Four equal sampled values are still four distinct labels; there are 4·3
ordered pairs of those labels. -/
theorem renSample_repeatedValue_smoke :
    renSampleMoment 2 (Set.univ : Set ℕ) (fun _ : Fin 4 => 0) = 12 := by
  rw [renSampleMoment_count]
  have hc : renSampleOccupancy (Set.univ : Set ℕ) (fun _ : Fin 4 => 0) = 4 := by
    unfold renSampleOccupancy
    simp
  rw [hc]
  norm_num [Nat.descFactorial]

end
end Falconer
