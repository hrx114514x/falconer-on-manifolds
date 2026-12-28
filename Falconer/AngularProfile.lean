import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring

/-!
# Discrete profile calculations for the angular tests

These are the normalization and summation steps in
`geo_eikonal/geodesic.md`, §§2 and 4. The cap estimate and counts of
occupied cells fed into these lemmas are still hypotheses of the calculation.
-/

open scoped BigOperators

namespace Falconer

/-- Subtract the reference linear dimension profile. -/
def profileExcess (m depth : ℕ → ℝ) (S : ℝ) (j : ℕ) : ℝ :=
  m j - S * depth j

theorem angular_shell_exponent_eq_excess_difference (m depth : ℕ → ℝ)
    (S : ℝ) (j p : ℕ) :
    m p - m j - S * (depth p - depth j) =
      profileExcess m depth S p - profileExcess m depth S j := by
  unfold profileExcess
  ring

/-- The angular-shell mean is bounded by the cardinality of the collection of
scales times the maximum exponent. The maximum is attained at a minimum
profile excess. -/
theorem angular_cap_mean_bound
    {R : ℝ} (hR : 1 ≤ R) (m depth : ℕ → ℝ) (S e : ℝ)
    (depths : Finset ℕ) (hne : depths.Nonempty) (p : ℕ) (mass : ℕ → ℝ)
    (hmass : ∀ j ∈ depths,
      mass j ≤ R ^ (m p - m j - S * (depth p - depth j) + e)) :
    ∃ j₀ ∈ depths,
      (∀ j ∈ depths, profileExcess m depth S j₀ ≤ profileExcess m depth S j) ∧
      ∑ j ∈ depths, mass j ≤ (depths.card : ℝ) *
        R ^ (profileExcess m depth S p - profileExcess m depth S j₀ + e) := by
  obtain ⟨j₀, hj₀, hmin⟩ := depths.exists_min_image (profileExcess m depth S) hne
  refine ⟨j₀, hj₀, hmin, ?_⟩
  calc
    _ ≤ ∑ _j ∈ depths, R ^ (profileExcess m depth S p - profileExcess m depth S j₀ + e) := by
      apply Finset.sum_le_sum
      intro j hj
      refine (hmass j hj).trans (Real.rpow_le_rpow_of_exponent_le hR ?_)
      rw [angular_shell_exponent_eq_excess_difference]
      exact add_le_add_right (sub_le_sub_left (hmin j hj) _) _
    _ = _ := by simp [nsmul_eq_mul]

/-- In the independent-angle graph estimate, the scaling factor cancels the
reference linear growth from the two endpoint profiles. -/
theorem two_endpoint_graph_normalization {R : ℝ} (hR : 0 < R)
    (m₁ m₂ depth : ℕ → ℝ) (S : ℝ) (a p : ℕ) :
    R ^ (2 * S * (depth p - depth a)) *
       R ^ (-(m₁ p - m₁ a)) * R ^ (-(m₂ p - m₂ a)) =
    R ^ (-(profileExcess m₁ depth S p - profileExcess m₁ depth S a) -
         (profileExcess m₂ depth S p - profileExcess m₂ depth S a)) := by
  rw [← Real.rpow_add hR, ← Real.rpow_add hR]
  congr 1
  unfold profileExcess
  ring

end Falconer
