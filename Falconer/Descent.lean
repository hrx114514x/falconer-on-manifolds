import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic

/-!
# Potential payment in the dyadic descent

Abstract the numerical normalization in `geo_eikonal/geodesic.md`, §6.
The hypotheses are a single transition estimate and its payment inequality.
This formalizes their algebraic consequence, not any of the six analytic
transition estimates, nor the assertion that the manuscript's potential pays for them.
-/

namespace Falconer

/-- In an interval of width at least `h`, a short-gap pair can be extended
to gap `h` without increasing its penalized cost. This is the exact
two-index widening step for the manuscript's potential. -/
theorem widen_potential_pair
    (A : ℕ → ℝ) (L : ℝ)
    (hLip : ∀ m n : ℕ, m ≤ n → |A n - A m| ≤ L * ((n : ℝ) - m))
    {a i j t h : ℕ} (hai : a ≤ i) (_hij : i ≤ j) (hjt : j ≤ t)
    (hwidth : a + h ≤ t) :
    ∃ i' j' : ℕ, a ≤ i' ∧ i' ≤ i ∧ j ≤ j' ∧ j' ≤ t ∧ i' + h ≤ j' ∧
      A i' + A j' ≤ A i + A j + L * max 0 ((h : ℝ) - j + i) := by
  by_cases hlong : i + h ≤ j
  · have hr : (i : ℝ) + h ≤ j := by exact_mod_cast hlong
    have hx : (h : ℝ) - j + i ≤ 0 := by linarith
    exact ⟨i, j, hai, le_rfl, le_rfl, hjt, hlong, by simp [max_eq_left hx]⟩
  · let k := min i (t - h)
    let l := k + h
    have hak : a ≤ k := le_min hai (by omega)
    have hki : k ≤ i := min_le_left _ _
    have hkth : k ≤ t - h := min_le_right _ _
    have hlt : l ≤ t := by dsimp [l]; omega
    have hjl : j ≤ l := by
      dsimp [l, k]
      rcases le_total i (t - h) with hcase | hcase
      · rw [min_eq_left hcase]
        omega
      · rw [min_eq_right hcase]
        omega
    refine ⟨k, l, hak, hki, hjl, hlt, le_rfl, ?_⟩
    have hneg : j < i + h := by omega
    have hreal : (j : ℝ) < (i : ℝ) + h := by exact_mod_cast hneg
    have hk0 := (abs_le.mp (hLip k i hki)).1
    have hl0 := (abs_le.mp (hLip j l hjl)).2
    have hlk : (l : ℝ) = (k : ℝ) + h := by simp [l]
    have hm : 0 ≤ (h : ℝ) - j + i := by linarith
    rw [max_eq_right hm]
    nlinarith [congrArg (fun z : ℝ => L * z) hlk]

/-- The penalized minimum over all pairs in an interval has a minimizer
whose gap is at least `h`, when that gap fits in the interval. -/
theorem exists_separated_potential_minimizer
    (A : ℕ → ℝ) (L : ℝ)
    (hLip : ∀ m n : ℕ, m ≤ n → |A n - A m| ≤ L * ((n : ℝ) - m))
    {a t h : ℕ} (hwidth : a + h ≤ t) :
    ∃ i j : ℕ, a ≤ i ∧ j ≤ t ∧ i + h ≤ j ∧
      ∀ u v : ℕ, a ≤ u → u ≤ v → v ≤ t →
        A i + A j ≤ A u + A v + L * max 0 ((h : ℝ) - v + u) := by
  let P := ((Finset.Icc a t).product (Finset.Icc a t)).filter
    (fun p : ℕ × ℕ => p.1 ≤ p.2)
  let F (p : ℕ × ℕ) := A p.1 + A p.2 + L * max 0 ((h : ℝ) - p.2 + p.1)
  have hat : a ≤ t := by omega
  have hP : P.Nonempty := ⟨(a, a), by simp [P, hat]⟩
  obtain ⟨⟨i, j⟩, hijP, hmin⟩ := P.exists_min_image F hP
  have hm : (a ≤ i ∧ i ≤ t) ∧ (a ≤ j ∧ j ≤ t) ∧ i ≤ j := by
    have hf := Finset.mem_filter.mp hijP
    have hp := Finset.mem_product.mp hf.1
    exact ⟨Finset.mem_Icc.mp hp.1, Finset.mem_Icc.mp hp.2, hf.2⟩
  obtain ⟨i', j', hai', _, _, hj't, hgap, hmove⟩ :=
    widen_potential_pair A L hLip hm.1.1 hm.2.2 hm.2.1.2 hwidth
  refine ⟨i', j', hai', hj't, hgap, fun u v hau huv hvt => hmove.trans (hmin (u, v) ?_)⟩
  simp [P, hau, huv, hvt, huv.trans hvt, hau.trans huv]

/-- Multiplying by the potential normalizer cancels a paid transition cost.
All exponents here are in natural logarithmic units (for the manuscript one
multiplies the exponents by `log R`). -/
theorem compensate_paid_transition
    (parent child parentA childA parentV childV cost loss err : ℝ)
    (hchild : 0 ≤ child)
    (htransition : parent ≤
      Real.exp (-2 * (childA - parentA) + cost + loss) * child + err)
    (hpay : cost ≤ childV - parentV) :
    Real.exp (parentV - 2 * parentA) * parent ≤
      Real.exp loss * (Real.exp (childV - 2 * childA) * child) +
        Real.exp (parentV - 2 * parentA) * err := by
  calc
    _ ≤ Real.exp (parentV - 2 * parentA) *
          (Real.exp (-2 * (childA - parentA) + cost + loss) * child + err) :=
      mul_le_mul_of_nonneg_left htransition (Real.exp_nonneg _)
    _ = Real.exp (parentV - 2 * childA + cost + loss) * child +
          Real.exp (parentV - 2 * parentA) * err := by
      rw [mul_add, ← mul_assoc, ← Real.exp_add]
      congr 2
      ring_nf
    _ ≤ Real.exp (loss + (childV - 2 * childA)) * child +
          Real.exp (parentV - 2 * parentA) * err := by
      exact add_le_add_right
        (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith)) hchild) _
    _ = _ := by rw [Real.exp_add, mul_assoc]

/-- Iterate a nonnegative multiplicative bound with an additive error.
The geometric factor also controls the accumulated errors. -/
theorem iterate_paid_transition
    (f : ℕ → ℝ) (a e : ℝ) (ha : 1 ≤ a) (he : 0 ≤ e)
    (hstep : ∀ n, f n ≤ a * f (n + 1) + e) (n : ℕ) :
    f 0 ≤ a ^ n * (f n + (n : ℝ) * e) := by
  induction n with
  | zero => simp
  | succ n ih =>
      have h_an : 0 ≤ a ^ n := pow_nonneg (by linarith) _
      have h_err : e + (n : ℝ) * e ≤ a * (((n : ℝ) + 1) * e) := by
        have hne : 0 ≤ ((n : ℝ) + 1) * e :=
          mul_nonneg (by positivity) he
        nlinarith [mul_le_mul_of_nonneg_right ha hne]
      calc
        f 0 ≤ a ^ n * (f n + (n : ℝ) * e) := ih
        _ ≤ a ^ n * (a * f (n + 1) + e + (n : ℝ) * e) :=
          mul_le_mul_of_nonneg_left (add_le_add_right (hstep n) _) h_an
        _ ≤ a ^ n * (a * f (n + 1) + a * (((n : ℝ) + 1) * e)) :=
          mul_le_mul_of_nonneg_left (by linarith) h_an
        _ = a ^ (n + 1) * (f (n + 1) + (↑(n + 1 : ℕ) : ℝ) * e) := by
          push_cast
          rw [pow_succ]
          ring

end Falconer
