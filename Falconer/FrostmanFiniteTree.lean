import Falconer.ClippedFrostman
import Falconer.FrostmanAtoms

/-! Positive mass finite atomic approximants on a supplied finite subdivision
tree. Empty cells have zero budget. Packing and eventual ball bounds are
separate geometric inputs. -/
open Set MeasureTheory
open scoped ENNReal NNReal BigOperators
namespace Falconer

noncomputable def frostmanOccupiedBudget {X N : Type*} (region : N → Set X)
    (diamBound : N → ℝ≥0∞) (s : ℝ) (n : N) : ℝ≥0∞ := by
  classical
  exact if (region n).Nonempty then diamBound n ^ s else 0

noncomputable def frostmanFiniteTreeCap {N : Type*} (children : N → Finset N)
    (budget : N → ℝ≥0∞) : ℕ → N → ℝ≥0∞
  | 0, n => budget n
  | k+1, n => min (budget n) (∑ j ∈ children n, frostmanFiniteTreeCap children budget k j)

theorem exists_positive_finite_tree_approximants {X N : Type*}
    [EMetricSpace X] [MeasurableSpace X] [BorelSpace X]
    {s : ℝ≥0} (root : N) (region : N → Set X) (children : N → Finset N)
    (D : N → ℝ≥0∞) (hFin : ∀ n, D n < ∞)
    (hDim : ↑s < dimH (region root))
    (hCov : ∀ n, region n ⊆ ⋃ j ∈ children n, region j)
    (hSub : ∀ n j, j ∈ children n → region j ⊆ region n)
    (hDiam : ∀ n, EMetric.diam (region n) ≤ D n) :
    ∃ m > (0:ℝ), ∀ k, ∃ (μ : Measure X) (support : Finset X),
      μ univ = ENNReal.ofReal m ∧ (↑support : Set X) ⊆ region root ∧
      μ (↑support : Set X)ᶜ = 0 ∧
      FrostmanAllocation region children
        (fun i n ↦ (frostmanFiniteTreeCap children (frostmanOccupiedBudget region D s) i n).toReal)
        k root m μ ∧
      m ≤ (frostmanFiniteTreeCap children (frostmanOccupiedBudget region D s) k root).toReal := by
  classical
  let B := frostmanOccupiedBudget region D (s:ℝ)
  let C := frostmanFiniteTreeCap children B
  have hbFin (n : N) : B n < ∞ := by
    unfold B frostmanOccupiedBudget
    split_ifs
    · exact ENNReal.rpow_lt_top_of_nonneg s.coe_nonneg (hFin n).ne
    · exact ENNReal.zero_lt_top
  have hCapFin (k : ℕ) (n : N) : C k n < ∞ := by
    cases k with
    | zero => exact hbFin n
    | succ k => exact (min_le_left _ _).trans_lt (hbFin n)
  have hRoot : 0 < μH[(s:ℝ)] (region root) := by
    rw [hausdorffMeasure_of_lt_dimH hDim]
    exact ENNReal.zero_lt_top
  obtain ⟨δ,hδ,hδfin,hδpos⟩ := exists_positive_finite_fixedHausdorff hRoot
  let μδ : OuterMeasure X := fixedHausdorffOuter (s:ℝ) δ
  let T := δ^(s:ℝ)
  let c := min T (μδ (region root))
  have hcp : 0 < c := lt_min (ENNReal.rpow_pos_of_nonneg hδ s.coe_nonneg) hδpos
  have hcFin : c < ∞ := (min_le_left _ _).trans_lt
    (ENNReal.rpow_lt_top_of_nonneg s.coe_nonneg hδfin.ne)
  have hLocal (n : N) : min T (μδ (region n)) ≤ B n := by
    unfold B frostmanOccupiedBudget
    split_ifs with he
    · exact clipped_fixedHausdorff_le_diam_bound s.coe_nonneg δ (D n) _ (hDiam n)
    · have hh : region n = ∅ := Set.not_nonempty_iff_eq_empty.mp he
      simp [hh,μδ]
  have hlow (k : ℕ) : c ≤ C k root :=
    clipped_outerMeasure_le_tree_capacity μδ T region children B hCov hLocal C
      (fun _ ↦ rfl) (fun _ _ ↦ rfl) k root
  let cap : ℕ → N → ℝ := fun k n ↦ (C k n).toReal
  have hrec (k : ℕ) (n : N) : cap (k+1) n ≤ ∑ j ∈ children n, cap k j := by
    change (C (k+1) n).toReal ≤ ∑ j ∈ children n, (C k j).toReal
    rw [← ENNReal.toReal_sum (fun j _ ↦ (hCapFin k j).ne)]
    apply ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr (fun j _ ↦ (hCapFin k j).ne))
    exact min_le_right _ _
  have hocc (n : N) (hn : 0 < cap 0 n) : (region n).Nonempty := by
    by_contra he
    change 0 < (B n).toReal at hn
    simp [B,frostmanOccupiedBudget,he] at hn
  refine ⟨c.toReal,ENNReal.toReal_pos hcp.ne' hcFin.ne,fun k ↦ ?_⟩
  have hm := ENNReal.toReal_mono (hCapFin k root).ne (hlow k)
  obtain ⟨μ, supp, hu, hs, hcar, ha⟩ :=
    exists_frostmanTreeAllocation region children cap hSub
      (fun _ _ ↦ ENNReal.toReal_nonneg) hrec hocc k root _ ENNReal.toReal_nonneg hm
  exact ⟨μ,supp,hu,hs,hcar,ha,hm⟩

end Falconer
