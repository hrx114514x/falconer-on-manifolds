import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-! The measurable coarse limit has genuine original product mass;
the tail is paid once by successive losses. -/
namespace Falconer
open Set MeasureTheory
open scoped ENNReal BigOperators

theorem plate_nested_tail_set {X : Type*} (G : ℕ → Set X)
    (hG : Antitone G) (j : ℕ) :
    G j \ (⋂ n, G n) = ⋃ n : ℕ, G (j+n) \ G (j+n+1) := by
  ext x
  constructor
  · rintro ⟨hx,hn⟩
    by_contra! hh
    have hall : ∀ n, x ∈ G (j+n) := by
      intro n
      induction n with
      | zero => simpa using hx
      | succ n ih =>
        by_contra hbad
        apply hh
        exact Set.mem_iUnion.mpr ⟨n,ih,hbad⟩
    apply hn
    apply Set.mem_iInter.mpr
    intro n
    exact hG (Nat.le_add_left n j) (hall n)
  · intro hx
    obtain ⟨n,h₁,h₂⟩ := Set.mem_iUnion.mp hx
    exact ⟨hG (Nat.le_add_right j n) h₁,fun h => h₂ (Set.mem_iInter.mp h (j+n+1))⟩

theorem plate_nested_tail_bound {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (G : ℕ → Set X) (hG : Antitone G)
    (L : ℕ → ℝ≥0∞) (hL : ∀ j, μ (G j \ G (j+1)) ≤ L j) (j : ℕ) :
    μ (G j \ (⋂ n,G n)) ≤ ∑' n : ℕ, L (j+n) := by
  rw [plate_nested_tail_set G hG j]
  exact (measure_iUnion_le _).trans (ENNReal.tsum_le_tsum fun n => hL (j+n))

theorem plate_nested_limit_measurable {X : Type*} [MeasurableSpace X]
    (G : ℕ → Set X) (hm : ∀ j, MeasurableSet (G j)) :
    MeasurableSet (⋂ n,G n) := MeasurableSet.iInter hm

theorem plate_nested_limit_mass_lower {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (G : ℕ → Set X) (hG : Antitone G)
    (hm : ∀ j, MeasurableSet (G j)) (L : ℕ → ℝ≥0∞)
    (hL : ∀ j, μ (G j \ G (j+1)) ≤ L j) (j : ℕ)
    (M : ℝ≥0∞) (hfin : (∑' n : ℕ, L (j+n)) ≠ ⊤) (hM : M + ∑' n : ℕ, L (j+n) ≤ μ (G j)) :
    M ≤ μ (⋂ n,G n) := by
  have hm' := plate_nested_limit_measurable G hm
  have hsub : (⋂ n,G n) ⊆ G j := iInter_subset _ j
  have h := plate_nested_tail_bound μ G hG L hL j
  have he : μ (G j \ (⋂ n,G n)) + μ (⋂ n,G n) = μ (G j) := by
    have he := measure_diff_add_inter (μ:=μ) (G j) hm'
    rwa [inter_eq_right.mpr hsub] at he
  have hh : M + ∑' n : ℕ, L (j+n) ≤ (∑' n : ℕ, L (j+n)) + μ (⋂ n,G n) := by
    rw [← he] at hM
    exact hM.trans (add_le_add_right h _)
  rw [add_comm M] at hh
  exact ENNReal.le_of_add_le_add_left hfin hh

end Falconer
