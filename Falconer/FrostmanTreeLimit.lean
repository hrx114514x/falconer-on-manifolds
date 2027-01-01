import Falconer.FrostmanFiniteTree
import Falconer.FrostmanLevel
import Falconer.WeakCompact

/-! Assemble the finite approximants and compact weak limit, with the
geometric bound on the cost of one spatial level as the remaining input. -/
open Set MeasureTheory Filter
open scoped ENNReal NNReal BigOperators
namespace Falconer

theorem exists_probabilityMeasure_of_tree_level_cost
    {X N J : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    [HasOuterApproxClosed X]
    {s : ℝ≥0} (root : N) (region : N → Set X) (children : N → Finset N)
    (D : N → ℝ≥0∞) (hFin : ∀ n, D n < ∞)
    (hDim : ↑s < dimH (region root))
    (hCov : ∀ n, region n ⊆ ⋃ j ∈ children n, region j)
    (hSub : ∀ n j, j ∈ children n → region j ⊆ region n)
    (hDiam : ∀ n, EMetric.diam (region n) ≤ D n)
    (hcell : ∀ n, MeasurableSet (region n))
    (U : J → Set X) (B : J → ℝ≥0∞) (ho : ∀ j, IsOpen (U j))
    (hlevel : ∀ j, ∃ n, frostmanLevelCost children
      (fun i ↦ by classical exact if (U j ∩ region i).Nonempty then D i ^ (s:ℝ) else 0)
      n root ≤ B j) :
    ∃ a : ℝ≥0∞, 0 < a ∧ a < ∞ ∧ ∃ μ : ProbabilityMeasure X,
      ∀ j, (μ : Measure X) (U j) ≤ a⁻¹ * B j := by
  classical
  let budget := frostmanOccupiedBudget region D (s:ℝ)
  let C := frostmanFiniteTreeCap children budget
  let c : ℕ → N → ℝ := fun k i ↦ (C k i).toReal
  have hBfin (i : N) : budget i < ∞ := by
    unfold budget frostmanOccupiedBudget
    split_ifs
    · exact ENNReal.rpow_lt_top_of_nonneg s.coe_nonneg (hFin i).ne
    · exact ENNReal.zero_lt_top
  have hcB (k : ℕ) (i : N) : C k i ≤ budget i := by
    cases k with
    | zero => exact le_rfl
    | succ => exact min_le_left _ _
  have hCfin (k : ℕ) (i : N) : C k i < ∞ := (hcB k i).trans_lt (hBfin i)
  have hrec (k : ℕ) (i : N) : c (k+1) i ≤ ∑ j ∈ children i, c k j := by
    change (C (k+1) i).toReal ≤ ∑ j ∈ children i, (C k j).toReal
    rw [← ENNReal.toReal_sum (fun j _ ↦ (hCfin k j).ne)]
    apply ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr (fun j _ ↦ (hCfin k j).ne))
    exact min_le_right _ _
  have hcb (k : ℕ) (i : N) : ENNReal.ofReal (c k i) ≤ D i ^ (s:ℝ) := by
    change ENNReal.ofReal (C k i).toReal ≤ _
    rw [ENNReal.ofReal_toReal (hCfin k i).ne]
    refine (hcB k i).trans ?_
    unfold budget frostmanOccupiedBudget
    split_ifs <;> simp
  obtain ⟨m, hm, h⟩ := exists_positive_finite_tree_approximants root region children D
    hFin hDim hCov hSub hDiam
  choose μ support hμ using h
  let a := ENNReal.ofReal m
  have ha : 0 < a := ENNReal.ofReal_pos.mpr hm
  have ha' : a < ∞ := ENNReal.ofReal_lt_top
  let ν : ℕ → ProbabilityMeasure X := fun k ↦
    ⟨a⁻¹ • μ k, ⟨by
      rw [Measure.smul_apply, (hμ k).1]; exact ENNReal.inv_mul_cancel ha.ne' ha'.ne⟩⟩
  refine ⟨a,ha,ha',?_⟩
  apply exists_probabilityMeasure_for_eventual_open_bounds (l := atTop) ν U _ ho
  intro j
  obtain ⟨n,hn⟩ := hlevel j
  filter_upwards [eventually_ge_atTop n] with k hnk
  have halloc : FrostmanAllocation region children c k root m (μ k) := (hμ k).2.2.2.1
  change (a⁻¹ • μ k) (U j) ≤ a⁻¹ * B j
  rw [Measure.smul_apply]
  apply mul_le_mul_left'
  exact (halloc.measure_le_levelCost hcell hSub (fun _ _ ↦ ENNReal.toReal_nonneg)
    hrec (U j) _ hcb n k hnk hm.le (hμ k).2.2.2.2).trans hn

end Falconer
