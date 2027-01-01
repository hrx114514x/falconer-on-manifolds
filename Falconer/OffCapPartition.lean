import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Complex.Basic
import Mathlib.MeasureTheory.Group.Arithmetic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.Ring

/-! A finite smooth telescoping partition on covered support. It never
divides by a normalizing function, even outside the covered set. -/

open Set MeasureTheory
open scoped BigOperators ContDiff

namespace Falconer

def offCapPartitionWeight {X : Type*} (χ : ℕ → X → ℝ) (i : ℕ) (x : X) : ℝ :=
  χ i x * ∏ j ∈ Finset.range i, (1 - χ j x)

theorem sum_offCapPartitionWeight {X : Type*} (χ : ℕ → X → ℝ) (x : X) (n : ℕ) :
    ∑ i ∈ Finset.range n, offCapPartitionWeight χ i x =
      1 - ∏ i ∈ Finset.range n, (1 - χ i x) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, Finset.prod_range_succ, offCapPartitionWeight]
    ring

theorem sum_offCapPartitionWeight_eq_one {X : Type*} (χ : ℕ → X → ℝ) (x : X) {n : ℕ}
    (h : ∃ i < n, χ i x = 1) : ∑ i ∈ Finset.range n, offCapPartitionWeight χ i x = 1 := by
  obtain ⟨i, hi, hix⟩ := h
  rw [sum_offCapPartitionWeight, Finset.prod_eq_zero (Finset.mem_range.mpr hi), sub_zero]
  simp [hix]

theorem offCapPartitionWeight_bounds {X : Type*} (χ : ℕ → X → ℝ) (i : ℕ) (x : X)
    (hχ : ∀ j, χ j x ∈ Icc (0 : ℝ) 1) :
    offCapPartitionWeight χ i x ∈ Icc 0 1 := by
  have h₀ (j : ℕ) : 0 ≤ 1 - χ j x := sub_nonneg.mpr (hχ j).2
  have h₁ (j : ℕ) : 1 - χ j x ≤ 1 := sub_le_self 1 (hχ j).1
  unfold offCapPartitionWeight
  refine ⟨mul_nonneg (hχ i).1 (Finset.prod_nonneg fun j _ => h₀ j), ?_⟩
  exact mul_le_one₀ (hχ i).2 (Finset.prod_nonneg fun j _ => h₀ j)
    (Finset.prod_le_one (fun j _ => h₀ j) (fun j _ => h₁ j))

theorem support_offCapPartitionWeight_subset {X : Type*} (χ : ℕ → X → ℝ) (i : ℕ) :
    Function.support (offCapPartitionWeight χ i) ⊆ Function.support (χ i) := by
  intro x hx hzero
  exact hx (by simp [offCapPartitionWeight, hzero])

theorem contDiff_offCapPartitionWeight
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (χ : ℕ → E → ℝ) (i : ℕ) (n : WithTop ℕ∞)
    (hχ : ∀ j, ContDiff ℝ n (χ j)) : ContDiff ℝ n (offCapPartitionWeight χ i) := by
  unfold offCapPartitionWeight
  exact (hχ i).mul (contDiff_prod (fun j _ => contDiff_const.sub (hχ j)))

/-- The sum is exact on the nonzero set of the original amplitude; the
identity does not require the bumps to cover the ambient chart. -/
theorem sum_offCapPartition_amplitude {X : Type*} (χ : ℕ → X → ℝ) (a : X → ℂ)
    (n : ℕ) (hcover : ∀ x, a x ≠ 0 → ∃ i < n, χ i x = 1) (x : X) :
    ∑ i ∈ Finset.range n, (offCapPartitionWeight χ i x : ℂ) * a x = a x := by
  by_cases ha : a x = 0
  · simp [ha]
  rw [← Finset.sum_mul, ← Complex.ofReal_sum, sum_offCapPartitionWeight_eq_one χ x (hcover x ha)]
  simp

theorem integral_offCapPartition_amplitude {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (χ : ℕ → X → ℝ) (a : X → ℂ) (n : ℕ)
    (hcover : ∀ x, a x ≠ 0 → ∃ i < n, χ i x = 1)
    (hI : ∀ i < n, Integrable (fun x => (offCapPartitionWeight χ i x : ℂ) * a x) μ) :
    (∫ x, a x ∂μ) =
      ∑ i ∈ Finset.range n, ∫ x, (offCapPartitionWeight χ i x : ℂ) * a x ∂μ := by
  rw [← integral_finset_sum (Finset.range n) (fun i hi => hI i (Finset.mem_range.mp hi))]
  exact integral_congr_ae (Filter.Eventually.of_forall fun x =>
    (sum_offCapPartition_amplitude χ a n hcover x).symm)

/-- Aggregate the box estimates while preserving the common frequency and
derivative factor. Bumped pieces are automatically integrable. -/
theorem norm_integral_offCapPartition_bound {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (χ : ℕ → X → ℝ) (a : X → ℂ) (n : ℕ)
    (hχ : ∀ i, Measurable (χ i))
    (hχB : ∀ i x, χ i x ∈ Icc (0 : ℝ) 1)
    (ha : Integrable a μ)
    (hcover : ∀ x, a x ≠ 0 → ∃ i < n, χ i x = 1)
    (C : ℕ → ℝ) (scale : ℝ)
    (hbound : ∀ i < n,
      ‖∫ x, (offCapPartitionWeight χ i x : ℂ) * a x ∂μ‖ ≤ C i * scale) :
    ‖∫ x, a x ∂μ‖ ≤ (∑ i ∈ Finset.range n, C i) * scale := by
  have hI (i : ℕ) (_ : i < n) :
      Integrable (fun x => (offCapPartitionWeight χ i x : ℂ) * a x) μ := by
    have hm : Measurable (offCapPartitionWeight χ i) :=
      (hχ i).mul ((Finset.range i).measurable_prod
        (fun j _ => measurable_const.sub (hχ j)))
    apply ha.bdd_mul (Complex.continuous_ofReal.measurable.comp hm).aestronglyMeasurable
    refine ⟨1, fun x => ?_⟩
    have hb := offCapPartitionWeight_bounds χ i x (fun j => hχB j x)
    simpa only [Function.comp_apply, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hb.1] using hb.2
  rw [integral_offCapPartition_amplitude μ χ a n hcover hI, Finset.sum_mul]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi => hbound i (Finset.mem_range.mp hi))

end Falconer
