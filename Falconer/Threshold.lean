import Mathlib.Tactic

/-!
# The sole exceptional integer in radial preparation

These are the arithmetic steps in `riem/main.md`, §1. They do not assert a
directional bootstrap or an oscillatory estimate.
-/

namespace Falconer

/-- In even dimension, no integer exponent lies in the exceptional interval. -/
theorem even_no_exceptional_integer
    (k n : ℕ) (χ : ℝ) (hχ : 0 < χ) :
    ¬ ((k : ℝ) + χ - 1 ≤ (n : ℝ) ∧ (n : ℝ) < k) := by
  rintro ⟨hlo, hhi⟩
  have hnk : n < k := by exact_mod_cast hhi
  have hc : ((n + 1 : ℕ) : ℝ) ≤ (k : ℝ) := by
    exact_mod_cast (Nat.succ_le_of_lt hnk)
  push_cast at hc
  linarith

/-- In odd dimension, the only integer exponent in the exceptional interval
is the floor of the half-dimension. -/
theorem odd_exceptional_integer_iff
    (k n : ℕ) (χ : ℝ) (hχ : 0 < χ) (hχ' : χ < 1 / 2) :
    ((k : ℝ) + 1 / 2 + χ - 1 ≤ (n : ℝ) ∧ (n : ℝ) < (k : ℝ) + 1 / 2) ↔
      n = k := by
  constructor
  · rintro ⟨hlo, hhi⟩
    apply le_antisymm
    · by_contra! hnk
      have hc : ((k + 1 : ℕ) : ℝ) ≤ (n : ℝ) := by
        exact_mod_cast (Nat.succ_le_of_lt hnk)
      push_cast at hc
      linarith
    · by_contra! hkn
      have hc : ((n + 1 : ℕ) : ℝ) ≤ (k : ℝ) := by
        exact_mod_cast (Nat.succ_le_of_lt hkn)
      push_cast at hc
      linarith
  · rintro rfl
    constructor <;> linarith

/-- The exponent in the mixed-rank patch estimate is strictly negative. -/
theorem mixed_rank_dyadic_exponent_neg
    (k : ℕ) (hk : 2 ≤ k) (s : ℝ) (hs : (k : ℝ) - 1 / 2 < s) :
    (k : ℝ) + 1 - 2 * s < 0 := by
  have hkr : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  linarith

end Falconer
