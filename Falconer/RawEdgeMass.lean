import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Prod
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic

namespace Falconer

private theorem sum_pair_prod {A B : Type*} (s : Finset A) (t : Finset B)
    (f : A → ℝ) (g : B → ℝ) :
    ∑ z ∈ s ×ˢ t, f z.1 * g z.2 = (∑ a ∈ s, f a) * (∑ b ∈ t, g b) := by
  rw [Finset.sum_product, Finset.sum_mul]
  simp only [Finset.mul_sum]

/-- Finite measurable disjoint child cells lying inside a parent supply
the mass-sum hypotheses without assuming that the children exhaust it. -/
theorem sum_child_measureReal_le {X A : Type*} [MeasurableSpace X]
    (μ : MeasureTheory.Measure X) [MeasureTheory.IsFiniteMeasure μ]
    (s : Finset A) (cell : A → Set X) (parent : Set X)
    (hd : Set.PairwiseDisjoint (↑s) cell)
    (hm : ∀ a ∈ s, MeasurableSet (cell a))
    (hs : ∀ a ∈ s, cell a ⊆ parent) :
    ∑ a ∈ s, μ.real (cell a) ≤ μ.real parent := by
  rw [← MeasureTheory.measureReal_biUnion_finset hd hm]
  exact MeasureTheory.measureReal_mono (Set.iUnion₂_subset hs)

/-- Discarded edges can be summed using raw masses, with no factor for the
number of four-cell tuples. Each edge consists of two child-cell pairs. -/
theorem sum_filtered_raw_edge_mass_le {A B : Type*}
    (s : Finset A) (t : Finset B) (reject : (A × B) × (A × B) → Prop)
    [DecidablePred reject] (m : A → ℝ) (n : B → ℝ) {M N : ℝ}
    (hm : ∀ a, 0 ≤ m a) (hn : ∀ b, 0 ≤ n b)
    (hM : ∑ a ∈ s, m a ≤ M) (hN : ∑ b ∈ t, n b ≤ N) :
    (∑ z ∈ ((s ×ˢ t) ×ˢ (s ×ˢ t)).filter reject,
      (m z.1.1 * n z.1.2) * (m z.2.1 * n z.2.2)) ≤ M ^ 2 * N ^ 2 := by
  have hms : 0 ≤ ∑ a ∈ s, m a := Finset.sum_nonneg fun a _ => hm a
  have hns : 0 ≤ ∑ b ∈ t, n b := Finset.sum_nonneg fun b _ => hn b
  refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
    (fun z _ _ => mul_nonneg (mul_nonneg (hm _) (hn _)) (mul_nonneg (hm _) (hn _)))).trans ?_
  rw [sum_pair_prod (s ×ˢ t) (s ×ˢ t)
    (fun z => m z.1 * n z.2) (fun z => m z.1 * n z.2), sum_pair_prod]
  have hprod := mul_le_mul hM hN hns (hms.trans hM)
  exact (mul_le_mul hprod hprod (mul_nonneg hms hns)
    (mul_nonneg (hms.trans hM) (hns.trans hN))).trans_eq (by ring)

/-- Once the oscillatory integral for each rejected edge is bounded by a
common factor times its four raw cell masses, sum the bounds without any
cardinality factor for the cells. -/
theorem sum_filtered_raw_edge_errors_le {A B : Type*}
    (s : Finset A) (t : Finset B) (reject : (A × B) × (A × B) → Prop)
    [DecidablePred reject] (m : A → ℝ) (n : B → ℝ)
    (err : (A × B) × (A × B) → ℝ) {M N ε : ℝ} (hε : 0 ≤ ε)
    (hm : ∀ a, 0 ≤ m a) (hn : ∀ b, 0 ≤ n b)
    (hM : ∑ a ∈ s, m a ≤ M) (hN : ∑ b ∈ t, n b ≤ N)
    (herr : ∀ z ∈ ((s ×ˢ t) ×ˢ (s ×ˢ t)).filter reject,
       err z ≤ ε * ((m z.1.1 * n z.1.2) * (m z.2.1 * n z.2.2))) :
    (∑ z ∈ ((s ×ˢ t) ×ˢ (s ×ˢ t)).filter reject, err z) ≤ ε * (M ^ 2 * N ^ 2) := by
  refine (Finset.sum_le_sum herr).trans ?_
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (sum_filtered_raw_edge_mass_le s t reject m n hm hn hM hN) hε

/-- The four child normalizers cancel against the squared splitting weights.
The restriction to nonzero child normalizers is explicit. -/
theorem split_normalizers_cancel_four (p₁ p₂ c₁ c₂ a b c d : ℝ)
    (hc₁ : c₁ ≠ 0) (hc₂ : c₂ ≠ 0) :
    ((c₁ / p₁)^2 * (c₂ / p₂)^2) *
      ((a / c₁ * (b / c₂)) * (c / c₁ * (d / c₂))) =
      ((a * b) * (c * d)) / (p₁ * p₂)^2 := by
  by_cases hp₁ : p₁ = 0
  · simp [hp₁]
  by_cases hp₂ : p₂ = 0
  · simp [hp₂]
  field_simp; ring

end Falconer
