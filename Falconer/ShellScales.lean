import Mathlib.Tactic.NormNum
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith

/-!
# Scale calculations for the curved shell estimate

This module checks the strict scale inequalities used to control the
stationary-phase remainders in `geo_eikonal/geodesic.md`, §3, and the
loss from the rectangular filter in §6. These lemmas do not supply an
oscillatory integral expansion.
-/

namespace Falconer

/-- The exponent of the square of the angular derivative budget, less the
shell width, has the margin stated in the manuscript. Here `s = σN`. -/
theorem shell_derivative_exponent_margin {s L w : ℝ} (hs : 0 ≤ s)
    (hw : 20 * s ≤ w) (hL : L ≤ w / 2 + s) :
    2 * (s + max 0 (L - 50 * s)) - w ≤ -18 * s := by
  by_cases h : L - 50 * s ≤ 0
  · rw [max_eq_left h]
    linarith
  · rw [max_eq_right (le_of_not_ge h)]
    linarith

/-- In base two, this is the bound on `A_*^2 / 2^(v-a)`.
A fixed multiplicative constant in a lower bound on `rD` is handled separately. -/
theorem shell_derivative_budget_ratio {s L w : ℝ} (hs : 0 ≤ s)
    (hw : 20 * s ≤ w) (hL : L ≤ w / 2 + s) :
    ((2 : ℝ) ^ (s + max 0 (L - 50 * s))) ^ (2 : ℕ) / (2 : ℝ) ^ w ≤
      (2 : ℝ) ^ (-18 * s) := by
  rw [← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2)]
  rw [← Real.rpow_sub (by norm_num : (0 : ℝ) < 2)]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  push_cast
  linarith [shell_derivative_exponent_margin hs hw hL]

/-- A contracting ratio to sufficiently high order absorbs a fixed polynomial
loss and leaves any prescribed negative power. -/
theorem shell_remainder_absorbs_polynomial {R q δ K T : ℝ}
    (hR : 1 ≤ R) (hq : 0 ≤ q) (hcontract : q ≤ R ^ (-δ)) (J : ℕ)
    (hbudget : K + T ≤ δ * (J : ℝ)) :
    q ^ J * R ^ K ≤ R ^ (-T) := by
  have hR0 : 0 < R := by linarith
  calc
    _ ≤ (R ^ (-δ)) ^ J * R ^ K :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hq hcontract _) (Real.rpow_nonneg hR0.le _)
    _ = R ^ ((-δ) * (J : ℝ) + K) := by
      rw [← Real.rpow_mul_natCast hR0.le, ← Real.rpow_add hR0]
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hR (by linarith)

/-- After the rectangular filter is reinserted by the ordinary triangle
inequality, the square of its factor still leaves a positive decay exponent. -/
theorem shell_gain_after_rectangular_filter {β ξ e : ℝ} (_hβ : 0 < β)
    (he : e ≤ β / 4) (hξ : ξ < β / 8) :
    -β + e + 2 * ξ < -β / 2 := by linarith

/-- The normalized costs in the graph-pruning integration by parts.
The manuscript only requires a margin of `26σN`; at the level of the listed
numerical upper bounds, the worst exponential factor is `2^(-38σN)`.
The geometric lower bound on the derivative is not proved here. -/
theorem graph_integration_by_parts_margin {s w C : ℝ} (hs : 0 ≤ s)
    (hw : 10 * s ≤ w) (hC : 0 ≤ C) :
    ((1 + C) + (2 : ℝ) ^ s + (2 : ℝ) ^ (w - 47 * s) +
      (2 : ℝ) ^ (w - 8 * s) + (2 : ℝ) ^ (w - 28 * s)) / (2 : ℝ) ^ (w + 30 * s) ≤
      (C + 5) * (2 : ℝ) ^ (-38 * s) := by
  have ht : (0 : ℝ) < 2 := by norm_num
  have dpos : 0 < (2 : ℝ) ^ (w + 30 * s) := Real.rpow_pos_of_pos ht _
  apply (div_le_iff₀ dpos).mpr
  rw [mul_assoc, ← Real.rpow_add ht]
  let B := (2 : ℝ) ^ (-38 * s + (w + 30 * s))
  have hmono (x : ℝ) (hx : x ≤ -38 * s + (w + 30 * s)) : (2 : ℝ) ^ x ≤ B :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) hx
  have h1 : (1 : ℝ) ≤ B := by simpa using hmono 0 (by linarith)
  have h2 := hmono s (by linarith)
  have h3 := hmono (w - 47 * s) (by linarith)
  have h4 := hmono (w - 8 * s) (by linarith)
  have h5 := hmono (w - 28 * s) (by linarith)
  have h6 : C ≤ C * B := by simpa using mul_le_mul_of_nonneg_left h1 hC
  change _ ≤ (C + 5) * B
  rw [add_mul]
  linarith

end Falconer
