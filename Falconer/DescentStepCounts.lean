import Mathlib

/-! Finite path counting for the six manuscript transitions.
Low steps are paid separately from expensive steps. The charge
maps below are explicit hypotheses about actual descriptor reach;
they are not silently inferred from a count of all depths. -/
open Set
open scoped BigOperators
namespace Falconer

inductive FalconerStep
  | suffix | low | high | direct | near | far
  deriving DecidableEq, Fintype

/-- Count charged strict decreases in a monotone integer depth
sequence. No cost is charged to equal-depth steps. -/
theorem descent_decrease_count
    (t : ℕ → ℕ) (n q : ℕ) (s : Finset ℕ) (hs : s ⊆ Finset.range n)
    (hmono : ∀ j < n, t (j+1) ≤ t j)
    (hdrop : ∀ j ∈ s, t (j+1)+q ≤ t j) :
    s.card*q ≤ t 0-t n := by
  have hstep : ∀ j ∈ Finset.range n, (if j ∈ s then q else 0) ≤ t j-t (j+1) := by
    intro j hj
    by_cases h : j ∈ s
    · simpa [h] using (Nat.le_sub_of_add_le (by simpa [add_comm] using hdrop j h))
    · simp [h]
  have H := Finset.sum_le_sum hstep
  have hsum : ∑ j ∈ Finset.range n, (if j ∈ s then q else 0) = s.card*q := by
    rw [← Finset.sum_filter]
    have he : (Finset.range n).filter (fun j => j ∈ s) = s := by
      ext j
      simp only [Finset.mem_filter]
      exact ⟨fun h => h.2,fun h => ⟨hs h,h⟩⟩
    rw [he]
    simp [nsmul_eq_mul]
  rw [hsum] at H
  have htel : ∑ j ∈ Finset.range n, (t j-t (j+1)) = t 0-t n := by
    have hmono' : ∀ m ≤ n, t m ≤ t 0 := by
      intro m hm
      induction m with
      | zero => rfl
      | succ m ih => exact (hmono m (by omega)).trans (ih (by omega))
    have hsum' : ∀ k ≤ n, ∑ j ∈ Finset.range k, (t j-t (j+1)) = t 0-t k := by
      intro k hk
      induction k with
      | zero => simp
      | succ k ih =>
        rw [Finset.sum_range_succ,ih (by omega)]
        have h₁ := hmono k (by omega)
        have h₂ := hmono' k (by omega)
        omega
    exact hsum' n le_rfl
  rwa [htel] at H

/-- High and direct steps reach distinct representatives when charged
injectively to a common finite set. -/
theorem descent_representative_count {α : Type*} (s : Finset ℕ)
    (repr : Finset α) (charge : ℕ → α)
    (hmem : ∀ j ∈ s, charge j ∈ repr)
    (hinj : Set.InjOn charge (s : Set ℕ)) :
    s.card ≤ repr.card := by
  exact Finset.card_le_card_of_injOn charge hmem (fun _ hi _ hj h => hinj hi hj h)

/-- At most one far step per angular episode. Every episode after the
first is entered from a high step. A near step either reaches a new
representative or is paired with the next direct step (or terminates).
Once these charge maps are verified, the expensive step bound follows
without charging a factor sigma to low steps. -/
theorem descent_nonlow_count_bound
    (kind : ℕ → FalconerStep) (n q N repCount : ℕ)
    (hq : 0 < q)
    (hSuffix : ((Finset.range n).filter (fun j => kind j = .suffix)).card*q ≤ N)
    (hHD : ((Finset.range n).filter (fun j => kind j = .high ∨ kind j = .direct)).card ≤ repCount)
    (hFar : ((Finset.range n).filter (fun j => kind j = .far)).card ≤
      1+((Finset.range n).filter (fun j => kind j = .high)).card)
    (hNear : ((Finset.range n).filter (fun j => kind j = .near)).card ≤
      repCount+((Finset.range n).filter (fun j => kind j = .direct)).card+1) :
    ((Finset.range n).filter (fun j => kind j ≠ .low)).card ≤
      N/q + 3*repCount+2 := by
  classical
  let S := Finset.range n
  let HD := S.filter (fun j => kind j = .high ∨ kind j = .direct)
  let H := S.filter (fun j => kind j = .high)
  let D := S.filter (fun j => kind j = .direct)
  have hHDsum : HD.card = H.card+D.card := by
    have hu : H ∪ D = HD := by
      ext j
      simp [HD,H,D, and_or_left]
    have hdis : Disjoint H D := by
      apply Finset.disjoint_left.mpr
      intro j hj hj'
      exact FalconerStep.noConfusion ((Finset.mem_filter.mp hj).2.symm.trans (Finset.mem_filter.mp hj').2)
    rw [← hu,Finset.card_union_of_disjoint hdis]
  have hdecomp : (S.filter (fun j => kind j ≠ .low)).card =
      (S.filter (fun j => kind j = .suffix)).card + HD.card +
      (S.filter (fun j => kind j = .near)).card + (S.filter (fun j => kind j = .far)).card := by
    dsimp [HD,S,H,D]
    generalize Finset.range n = s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert j s hj ih =>
      cases h : kind j <;> simp [Finset.filter_insert, hj, h, ih, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm]
  have hsuf : ((S.filter (fun j => kind j = .suffix)).card) ≤ N/q :=
    (Nat.le_div_iff_mul_le hq).mpr hSuffix
  rw [hdecomp]
  change _ ≤ _
  have hhd : HD.card ≤ repCount := hHD
  have hfar : (S.filter (fun j => kind j = .far)).card ≤ 1+H.card := hFar
  have hnear : (S.filter (fun j => kind j = .near)).card ≤ repCount+D.card+1 := hNear
  omega

end Falconer
