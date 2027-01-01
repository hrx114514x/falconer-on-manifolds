import Mathlib.Topology.MetricSpace.HausdorffDimension
import Mathlib.Tactic

open Set MeasureTheory
open scoped ENNReal NNReal BigOperators

namespace Falconer

theorem ennreal_min_add_le (T x y : ℝ≥0∞) :
    min T (x+y) ≤ min T x + min T y := by
  by_cases hx : T ≤ x
  · rw [min_eq_left hx]
    exact (min_le_left _ _).trans le_self_add
  by_cases hy : T ≤ y
  · rw [min_eq_left hy]
    exact (min_le_left _ _).trans le_add_self
  rw [min_eq_right (le_of_not_ge hx),min_eq_right (le_of_not_ge hy)]
  exact min_le_right _ _

theorem clipped_outerMeasure_finset_cover {X ι : Type*} (μ : OuterMeasure X)
    (T : ℝ≥0∞) (s : Finset ι) (A : ι → Set X) {E : Set X}
    (h : E ⊆ ⋃ i ∈ s, A i) :
    min T (μ E) ≤ ∑ i ∈ s, min T (μ (A i)) := by
  apply (min_le_min le_rfl (μ.mono h)).trans
  clear h
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.set_biUnion_insert]
    exact (min_le_min le_rfl (measure_union_le (μ := μ) (A i) (⋃ j ∈ s, A j))).trans
      ((ennreal_min_add_le T (μ (A i)) (μ (⋃ j ∈ s, A j))).trans (add_le_add_left ih (min T (μ (A i)))))

/-- A bounded clipped outer measure can be propagated down either branch of
the finite-capacity recurrence whenever every parent is covered by its children. -/
theorem clipped_outerMeasure_le_tree_capacity {X N : Type*} (μ : OuterMeasure X)
    (T : ℝ≥0∞) (region : N → Set X) (children : N → Finset N) (localBound : N → ℝ≥0∞)
    (hCover : ∀ n, region n ⊆ ⋃ c ∈ children n, region c)
    (hLocal : ∀ n, min T (μ (region n)) ≤ localBound n)
    (cap : ℕ → N → ℝ≥0∞) (hbase : ∀ n, cap 0 n = localBound n)
    (hstep : ∀ k n, cap (k+1) n = min (localBound n) (∑ c ∈ children n, cap k c)) :
    ∀ k n, min T (μ (region n)) ≤ cap k n := by
  intro k
  induction k with
  | zero => intro n; rw [hbase]; exact hLocal n
  | succ k ih =>
    intro n
    rw [hstep]
    exact le_min (hLocal n) ((clipped_outerMeasure_finset_cover μ T _ _ (hCover n)).trans
      (Finset.sum_le_sum fun c _ ↦ ih c))

section Scale

variable {X : Type*} [EMetricSpace X]

noncomputable def fixedHausdorffOuter (s : ℝ) (δ : ℝ≥0∞) : OuterMeasure X :=
  OuterMeasure.mkMetric'.pre (fun A ↦ EMetric.diam A ^ s) δ

theorem exists_positive_finite_fixedHausdorff [MeasurableSpace X] [BorelSpace X]
    {s : ℝ} {E : Set X} (hE : 0 < μH[s] E) :
    ∃ δ : ℝ≥0∞, 0 < δ ∧ δ < ∞ ∧ 0 < fixedHausdorffOuter s δ E := by
  have heq : μH[s] E = ⨆ n : ℕ, fixedHausdorffOuter s (↑n)⁻¹ E := by
    change (Measure.mkMetric (fun r ↦ r^s)).toOuterMeasure E = _
    rw [Measure.mkMetric_toOuterMeasure,OuterMeasure.mkMetric,
      OuterMeasure.mkMetric'.eq_iSup_nat,OuterMeasure.iSup_apply]
    rfl
  rw [heq, lt_iSup_iff] at hE
  obtain ⟨n,hn⟩ := hE
  refine ⟨(↑(n+1) : ℝ≥0∞)⁻¹, by simp, by simp, ?_⟩
  apply hn.trans_le
  apply OuterMeasure.mkMetric'.mono_pre
  exact ENNReal.inv_le_inv.mpr (by exact_mod_cast Nat.le_succ n)

theorem clipped_fixedHausdorff_le_diam_bound {s : ℝ} (hs : 0 ≤ s)
    (δ L : ℝ≥0∞) (A : Set X) (hA : EMetric.diam A ≤ L) :
    min (δ ^ s) (fixedHausdorffOuter s δ A) ≤ L ^ s := by
  by_cases h : L ≤ δ
  · exact (min_le_right _ _).trans
      ((OuterMeasure.mkMetric'.pre_le (m := fun B : Set X ↦ EMetric.diam B ^ s)
        (hA.trans h)).trans (ENNReal.rpow_le_rpow hA hs))
  · exact (min_le_left _ _).trans (ENNReal.rpow_le_rpow (le_of_not_ge h) hs)

/-- A positive, finite root budget which is independent of the truncation depth.
No finiteness assumption is imposed on the Hausdorff measure of the root. -/
theorem exists_positive_clipped_tree_budget [MeasurableSpace X] [BorelSpace X]
    {N : Type*} {s : ℝ} (hs : 0 ≤ s) (root : N) (region : N → Set X)
    (children : N → Finset N) (diamBound : N → ℝ≥0∞)
    (hRoot : 0 < μH[s] (region root))
    (hCover : ∀ n, region n ⊆ ⋃ c ∈ children n, region c)
    (hDiam : ∀ n, EMetric.diam (region n) ≤ diamBound n)
    (cap : ℕ → N → ℝ≥0∞) (hbase : ∀ n, cap 0 n = diamBound n ^ s)
    (hstep : ∀ k n, cap (k+1) n = min (diamBound n ^ s) (∑ c ∈ children n, cap k c)) :
    ∃ c : ℝ≥0∞, 0 < c ∧ c < ∞ ∧ ∀ k, c ≤ cap k root := by
  obtain ⟨δ,hδ,hδfin,hδpos⟩ := exists_positive_finite_fixedHausdorff hRoot
  let c := min (δ^s) (fixedHausdorffOuter s δ (region root))
  refine ⟨c,lt_min (ENNReal.rpow_pos_of_nonneg hδ hs) hδpos, ?_, ?_⟩
  · exact (min_le_left _ _).trans_lt (ENNReal.rpow_lt_top_of_nonneg hs hδfin.ne)
  · exact fun k ↦ clipped_outerMeasure_le_tree_capacity (fixedHausdorffOuter s δ) (δ^s)
      region children (fun n ↦ diamBound n ^ s) hCover
      (fun n ↦ clipped_fixedHausdorff_le_diam_bound hs δ (diamBound n) (region n) (hDiam n))
      cap hbase hstep k root

theorem exists_positive_clipped_tree_budget_of_lt_dimH [MeasurableSpace X] [BorelSpace X]
    {N : Type*} {s : ℝ≥0} (root : N) (region : N → Set X)
    (children : N → Finset N) (diamBound : N → ℝ≥0∞)
    (hRoot : ↑s < dimH (region root))
    (hCover : ∀ n, region n ⊆ ⋃ c ∈ children n, region c)
    (hDiam : ∀ n, EMetric.diam (region n) ≤ diamBound n)
    (cap : ℕ → N → ℝ≥0∞) (hbase : ∀ n, cap 0 n = diamBound n ^ (s : ℝ))
    (hstep : ∀ k n, cap (k+1) n =
      min (diamBound n ^ (s : ℝ)) (∑ c ∈ children n, cap k c)) :
    ∃ c : ℝ≥0∞, 0 < c ∧ c < ∞ ∧ ∀ k, c ≤ cap k root :=
  exists_positive_clipped_tree_budget s.coe_nonneg root region children diamBound
    (by rw [hausdorffMeasure_of_lt_dimH hRoot]; exact ENNReal.zero_lt_top) hCover hDiam cap hbase hstep

end Scale
end Falconer
