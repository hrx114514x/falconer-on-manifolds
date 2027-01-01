import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Analysis.NormedSpace.OperatorNorm.Basic

/-!
# Algebra of the inverse stationary-phase coefficients

This is the formal algebra in §3 of geo_eikonal/geodesic.md. The coefficients
can belong to a noncommutative ring: multiplication models composition, with
the stationary-phase operator on the left. No stationary-phase expansion,
operator order estimate, or boundedness of differential operators is assumed
globally or proved by these algebraic identities.
-/

open scoped PowerSeries

namespace Falconer
namespace ShellInverse

variable {A : Type*} [Ring A]

/-- Full formal left multiplier inverse; the unit is the order-zero operator. -/
noncomputable def inverse (L : A⟦X⟧) (u : Aˣ) : A⟦X⟧ :=
  PowerSeries.invOfUnit L u

@[simp] theorem coeff_inverse_zero (L : A⟦X⟧) (u : Aˣ) :
    PowerSeries.coeff A 0 (inverse L u) = ↑u⁻¹ := by
  rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, inverse,
    PowerSeries.constantCoeff_invOfUnit]

/-- The recurrence B_n = -L_0⁻¹ ∑_{i+j=n, i>0} L_i B_j.
The condition j<n excludes exactly the i=0 term. -/
theorem coeff_inverse_of_pos (L : A⟦X⟧) (u : Aˣ) {n : ℕ} (hn : 0 < n) :
    PowerSeries.coeff A n (inverse L u) =
      -(↑u⁻¹ : A) * ∑ x ∈ (Finset.antidiagonal n).filter (fun x => 0 < x.1),
        PowerSeries.coeff A x.1 L * PowerSeries.coeff A x.2 (inverse L u) := by
  rw [inverse, PowerSeries.coeff_invOfUnit, if_neg hn.ne', Finset.sum_filter]
  congr 1
  apply Finset.sum_congr rfl
  intro x hx
  have h := Finset.mem_antidiagonal.mp hx
  have he : x.2 < n ↔ 0 < x.1 := by omega
  simp only [he]

/-- Retain exactly the orders below J. -/
noncomputable def jet (J : ℕ) (F : A⟦X⟧) : A⟦X⟧ :=
  PowerSeries.mk fun n => if n < J then PowerSeries.coeff A n F else 0

@[simp] theorem coeff_jet (J : ℕ) (F : A⟦X⟧) (n : ℕ) :
    PowerSeries.coeff A n (jet J F) = if n < J then PowerSeries.coeff A n F else 0 :=
  PowerSeries.coeff_mk _ _

/-- Multiplying the jets gives the same order-n coefficient as full multiplication
for every order before truncation. This holds without commutativity. -/
theorem coeff_jet_mul_jet_of_lt (J : ℕ) (F G : A⟦X⟧) {n : ℕ} (hn : n < J) :
    PowerSeries.coeff A n (jet J F * jet J G) = PowerSeries.coeff A n (F * G) := by
  rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul]
  apply Finset.sum_congr rfl
  intro x hx
  have h := Finset.mem_antidiagonal.mp hx
  simp only [coeff_jet, if_pos (show x.1 < J by omega), if_pos (show x.2 < J by omega)]

/-- Every order below J in the product of the truncated operators is the identity
coefficient. This includes order zero, not just cancellation at positive orders. -/
theorem coeff_cancel_of_lt (L : A⟦X⟧) (u : Aˣ)
    (hL : PowerSeries.constantCoeff A L = u) {J n : ℕ} (hn : n < J) :
    PowerSeries.coeff A n (jet J L * jet J (inverse L u)) =
      if n = 0 then 1 else 0 := by
  rw [coeff_jet_mul_jet_of_lt J L (inverse L u) hn, inverse,
    PowerSeries.mul_invOfUnit L u hL, PowerSeries.coeff_one]

/-- The uncancelled polynomial part, excluding the independent
analytic stationary-phase remainder. -/
noncomputable def remainder (J : ℕ) (L : A⟦X⟧) (u : Aˣ) : A⟦X⟧ :=
  jet J L * jet J (inverse L u) - 1

theorem coeff_remainder_eq_zero_of_lt (L : A⟦X⟧) (u : Aˣ)
    (hL : PowerSeries.constantCoeff A L = u) {J n : ℕ} (hn : n < J) :
    PowerSeries.coeff A n (remainder J L u) = 0 := by
  rw [remainder, map_sub, coeff_cancel_of_lt L u hL hn, PowerSeries.coeff_one, sub_self]

/-- There are no product coefficients at orders beyond 2J-2. -/
theorem coeff_jet_mul_jet_eq_zero_of_large (F G : A⟦X⟧) {J n : ℕ}
    (hn : 2 * J ≤ n + 1) :
    PowerSeries.coeff A n (jet J F * jet J G) = 0 := by
  rw [PowerSeries.coeff_mul]
  apply Finset.sum_eq_zero
  intro x hx
  have h := Finset.mem_antidiagonal.mp hx
  by_cases hi : x.1 < J
  · have hj : ¬ x.2 < J := by omega
    simp [coeff_jet, hi, hj]
  · simp [coeff_jet, hi]

/-- For J>0 all remaining coefficients are supported on J ≤ n ≤ 2J-2. -/
theorem coeff_remainder_eq_zero_of_large (L : A⟦X⟧) (u : Aˣ)
    {J n : ℕ} (hJ : 0 < J) (hn : 2 * J ≤ n + 1) :
    PowerSeries.coeff A n (remainder J L u) = 0 := by
  have hn0 : n ≠ 0 := by omega
  rw [remainder, map_sub, coeff_jet_mul_jet_eq_zero_of_large _ _ hn,
    PowerSeries.coeff_one, if_neg hn0, sub_zero]

/-- Exact algebraic form of the inverse error starting at order `J`. -/
theorem X_pow_dvd_remainder (L : A⟦X⟧) (u : Aˣ)
    (hL : PowerSeries.constantCoeff A L = u) (J : ℕ) :
    (PowerSeries.X : A⟦X⟧) ^ J ∣ remainder J L u :=
  PowerSeries.X_pow_dvd_iff.mpr (fun _ hn => coeff_remainder_eq_zero_of_lt L u hL hn)

/-- If a filtered coefficient ring models operator orders, inverse
coefficient number `n` stays in order at most `2*n`.
The multiplicativity of the order filtration is an explicit hypothesis. -/
theorem inverse_coeff_order_le (L : A⟦X⟧) (u : Aˣ)
    (P : ℕ → AddSubgroup A)
    (hMul : ∀ {i j a b}, a ∈ P i → b ∈ P j → a * b ∈ P (i + j))
    (hInv : (↑u⁻¹ : A) ∈ P 0)
    (hL : ∀ n, PowerSeries.coeff A n L ∈ P (2 * n)) :
    ∀ n, PowerSeries.coeff A n (inverse L u) ∈ P (2 * n) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n = 0
    · subst n
      simpa using hInv
    · rw [coeff_inverse_of_pos L u (Nat.pos_of_ne_zero hn)]
      have hSum :
          (∑ x ∈ (Finset.antidiagonal n).filter (fun x => 0 < x.1),
            PowerSeries.coeff A x.1 L * PowerSeries.coeff A x.2 (inverse L u)) ∈ P (2 * n) := by
        apply AddSubgroup.sum_mem
        intro x hx
        have hx' := Finset.mem_filter.mp hx
        have hj := Finset.mem_antidiagonal.mp hx'.1
        have hxlt : x.2 < n := by omega
        have hprod := hMul (hL x.1) (ih x.2 hxlt)
        rw [← Nat.mul_add, hj] at hprod
        exact hprod
      simpa only [zero_add] using hMul ((P 0).neg_mem hInv) hSum

/-- A normalized coefficient bound gives a polynomial remainder controlled
by `q^J` at scales `0 ≤ q ≤ 1`. It does not account for the independent
analytic error of a stationary-phase expansion. -/
theorem weighted_remainder_le {V : Type*} [NormedRing V]
    (L : V⟦X⟧) (u : Vˣ) (hL : PowerSeries.constantCoeff V L = u) (J : ℕ)
    {q C : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hC : 0 ≤ C)
    (hcoeff : ∀ n, J ≤ n → n < 2 * J →
      ‖PowerSeries.coeff V n (remainder J L u)‖ ≤ C) :
    (∑ n ∈ Finset.range (2 * J), q ^ n * ‖PowerSeries.coeff V n (remainder J L u)‖) ≤
      ((2 * J : ℕ) : ℝ) * (q ^ J * C) := by
  calc
    _ ≤ ∑ _ ∈ Finset.range (2 * J), q ^ J * C := by
      apply Finset.sum_le_sum
      intro n hn
      by_cases hnJ : n < J
      · rw [coeff_remainder_eq_zero_of_lt L u hL hnJ, norm_zero, mul_zero]
        exact mul_nonneg (pow_nonneg hq0 _) hC
      · have hJn := Nat.le_of_not_gt hnJ
        have hb := hcoeff n hJn (Finset.mem_range.mp hn)
        exact (mul_le_mul_of_nonneg_left hb (pow_nonneg hq0 _)).trans
          (mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hq0 hq1 hJn) hC)
    _ = _ := by simp [nsmul_eq_mul]

end ShellInverse
end Falconer
