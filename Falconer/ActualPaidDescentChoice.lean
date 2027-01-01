import Falconer.ActualDescentSchedule
import Falconer.ActualDescentLosses

open Set
open scoped BigOperators
namespace Falconer
noncomputable section

/-- Select an actual child maximizing the paid nonnegative energy.
A terminal vertex stays fixed. -/
def actualPaidDescentNext {X : Type*} (child : X→Finset X) (F : X→ℝ) (x : X) : X := by
  classical
  exact if h : (child x).Nonempty then Classical.choose ((child x).exists_max_image F h) else x

theorem actualPaidDescentNext_spec {X : Type*} (child : X→Finset X) (F : X→ℝ) (x : X)
    (h : (child x).Nonempty) :
    actualPaidDescentNext child F x∈child x ∧
      ∀ y∈child x, F y≤F (actualPaidDescentNext child F x) := by
  classical
  unfold actualPaidDescentNext
  simp only [dif_pos h]
  exact Classical.choose_spec ((child x).exists_max_image F h)

theorem actualPaidDescentNext_terminal {X : Type*} (child : X→Finset X)
    (F : X→ℝ) (x : X) (h : ¬(child x).Nonempty) :
    actualPaidDescentNext child F x=x := by
  classical
  simp [actualPaidDescentNext,h]

def actualPaidDescentPath {X : Type*} (child : X→Finset X) (F : X→ℝ) (x : X) : ℕ→X
  | 0 => x
  | n+1 => actualPaidDescentNext child F (actualPaidDescentPath child F x n)

/-- The actual maximal path reaches a terminal state within the
strictly decreasing natural rank, and every earlier step is a true
selected child. No infinite-choice hypothesis is needed. -/
theorem actualPaidDescent_terminal_exists {X : Type*} (child : X→Finset X)
    (F : X→ℝ) (rank : X→ℕ) (hRank : ∀ x y, y∈child x → rank y<rank x) (x : X) :
    ∃ n≤rank x, ¬(child (actualPaidDescentPath child F x n)).Nonempty ∧
      ∀ j<n, actualPaidDescentPath child F x (j+1)∈child (actualPaidDescentPath child F x j) := by
  classical
  let path := actualPaidDescentPath child F x
  have H : ∃ n≤rank x, ¬(child (path n)).Nonempty := by
    by_contra! hn
    have H' : ∀ n≤rank x+1, rank (path n)+n≤rank x := by
      intro n hn'
      induction n with
      | zero => simp [path,actualPaidDescentPath]
      | succ n ih =>
        have h := (actualPaidDescentNext_spec child F _ (hn n (by omega))).1
        have hdrop := hRank (path n) (path (n+1)) h
        have hprev := ih (by omega)
        omega
    have HH := H' (rank x+1) le_rfl
    omega
  have Hex : ∃ n, ¬(child (path n)).Nonempty := by obtain ⟨n,_,hn⟩ := H; exact ⟨n,hn⟩
  let n := Nat.find Hex
  have hn : n≤rank x := by obtain ⟨k,hk,hk'⟩ := H; exact (Nat.find_min' Hex hk').trans hk
  refine ⟨n,hn,Nat.find_spec Hex,?_⟩
  intro j hj
  have h : (child (path j)).Nonempty := by
    by_contra h'
    have H := Nat.find_min' Hex h'
    omega
  exact (actualPaidDescentNext_spec child F _ h).1

/-- A polynomially bounded finite sum over actual children is paid
by the maximum actual child, with the branching factor recorded as a
separate exponent. The error is not multiplied by the branch count. -/
theorem actualPaidDescent_step_max {X : Type*} (child : X→Finset X)
    (F loss branch : X→ℝ) {R err : ℝ}
    (hR : 1≤R) (herr : 0≤err) (hF : ∀ x, 0≤F x)
    (hloss : ∀ x, 0≤loss x) (hbranch : ∀ x, 0≤branch x)
    (hcard : ∀ x, ((child x).card:ℝ)≤R^(branch x))
    (hstep : ∀ x, (child x).Nonempty →
      F x≤R^(loss x)*(∑ y∈child x,F y)+err) (x : X) :
    F x≤R^(loss x+branch x)*F (actualPaidDescentNext child F x)+err := by
  have hRp : 0<R := by linarith
  by_cases ht : (child x).Nonempty
  · have H := (actualPaidDescentNext_spec child F x ht).2
    have hsum : (∑ y∈child x,F y)≤R^(branch x)*F (actualPaidDescentNext child F x) := by
      calc
        _ ≤ ∑ _y∈child x,F (actualPaidDescentNext child F x) := Finset.sum_le_sum H
        _ = ((child x).card:ℝ)*F (actualPaidDescentNext child F x) := by simp [nsmul_eq_mul]
        _ ≤ _ := mul_le_mul_of_nonneg_right (hcard x) (hF _)
    refine (hstep x ht).trans ((add_le_add_right (mul_le_mul_of_nonneg_left hsum (by positivity)) _).trans_eq ?_)
    rw [Real.rpow_add hRp,mul_assoc]
  · rw [actualPaidDescentNext_terminal child F x ht]
    exact (le_mul_of_one_le_left (hF x) (Real.one_le_rpow hR (add_nonneg (hloss x) (hbranch x)))).trans
      (le_add_of_nonneg_right herr)
end
end Falconer
