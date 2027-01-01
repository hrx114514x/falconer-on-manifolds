import Falconer.RenBranchStructuredEndpoint
import Falconer.RenMultiscaleDepthGain

namespace Falconer
noncomputable section
open Classical Finset Set
open scoped BigOperators

/-- Actual labelled interval lengths telescope over the exact original
structured schedule, including the bounded terminal remainder. -/
theorem renStructured_interval_depth_sum (N N' n : ℕ) (a b : ℕ→ℕ)
    (hN : N' ≤ N) (ha : a n=N')
    (horder : ∀ i<n,a i<b i ∧ b i ≤ N' ∧ b i ≤ a (i+1))
    (hgap : ∀ i ≤ n,(if i=0 then 0 else b (i-1)) ≤ a i) :
    let p := renStructuredForwardEndpoint N n a b
    let l := fun j:ℕ=>(p (j+1):ℝ)-p j
    (∀ j<2*n+2,0 ≤ l j) ∧
    (∑ j∈Finset.range (2*n+2),l j)=(N:ℝ) ∧
    (∑ j∈(Finset.range n).image (fun i=>2*i+1),l j)=∑ i∈Finset.range n,((b i:ℝ)-a i) := by
  dsimp only
  let p := renStructuredForwardEndpoint N n a b
  let l := fun j:ℕ=>(p (j+1):ℝ)-p j
  have hmono := renStructuredForwardEndpoint_monotone N N' n a b hN ha horder hgap
  have hnon (j) (hj : j<2*n+2) : 0 ≤ l j := sub_nonneg.mpr (by exact_mod_cast hmono j hj)
  have htel (k : ℕ) : (∑ j∈Finset.range k,l j)=(p k:ℝ)-p 0 := by
    induction k with
    | zero => simp
    | succ k ih => rw [Finset.sum_range_succ,ih]; unfold l; ring
  refine ⟨hnon,?_,?_⟩
  · rw [htel]
    unfold p
    rw [renStructuredForwardEndpoint_final,renStructuredForwardEndpoint_initial,Nat.cast_zero,sub_zero]
  · rw [Finset.sum_image]
    · apply Finset.sum_congr rfl
      intro j hj
      have H := renStructuredForwardEndpoint_high N n a b j (Finset.mem_range.mp hj)
      change (p (2*j+1+1):ℝ)-p (2*j+1)=_
      unfold p
      rw [show 2*j+1+1=2*j+2 by omega,H.1,H.2]
    · intro i hi j hj he
      omega

/-- All short actual intervals can be charged by their number times
the shortness threshold; every high interval remains outside the
discarded depths. -/
theorem renStructured_short_bad_depth (N N' n : ℕ) (a b : ℕ→ℕ)
    (hN : N' ≤ N) (ha : a n=N')
    (horder : ∀ i<n,a i<b i ∧ b i ≤ N' ∧ b i ≤ a (i+1))
    (hgap : ∀ i ≤ n,(if i=0 then 0 else b (i-1)) ≤ a i)
    (τ : ℝ) (hτ : 0 ≤ τ)
    (hhigh : ∀ i<n,τ*(N:ℝ) ≤ (b i:ℝ)-a i) :
    let p := renStructuredForwardEndpoint N n a b
    let l := fun j:ℕ=>(p (j+1):ℝ)-p j
    let I := Finset.range (2*n+2)
    let H := (Finset.range n).image (fun i=>2*i+1)
    let B := I.filter (fun i=>l i<τ*(N:ℝ))
    H ⊆ I ∧ B ⊆ I ∧ Disjoint H B ∧
    (∑ j∈B,l j) ≤ (2*n+2:ℕ)*τ*(N:ℝ) := by
  dsimp only
  let p := renStructuredForwardEndpoint N n a b
  let l := fun j:ℕ=>(p (j+1):ℝ)-p j
  let I := Finset.range (2*n+2)
  let H := (Finset.range n).image (fun i=>2*i+1)
  let B := I.filter (fun i=>l i<τ*(N:ℝ))
  have hH : H ⊆ I := by
    intro j hj
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hj
    apply Finset.mem_range.mpr
    have hi' := Finset.mem_range.mp hi
    omega
  have hB : B ⊆ I := Finset.filter_subset _ _
  refine ⟨hH,hB,?_,?_⟩
  · apply Finset.disjoint_left.mpr
    intro j hjH hjB
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hjH
    have hi' := Finset.mem_range.mp hi
    have H := renStructuredForwardEndpoint_high N n a b i hi'
    have hj := (Finset.mem_filter.mp hjB).2
    change (p (2*i+1+1):ℝ)-p (2*i+1)<τ*(N:ℝ) at hj
    unfold p at hj
    rw [show 2*i+1+1=2*i+2 by omega,H.1,H.2] at hj
    exact (not_lt_of_ge (hhigh i hi')) hj
  · calc
      _  ≤  ∑ _j∈B,τ*(N:ℝ) := Finset.sum_le_sum (fun i hi=>(Finset.mem_filter.mp hi).2.le)
      _ = B.card*τ*(N:ℝ) := by simp [nsmul_eq_mul]; ring
      _  ≤  _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by
        have := Finset.card_le_card hB
        simpa [I] using (show (B.card:ℝ) ≤ I.card by exact_mod_cast this)) hτ) (Nat.cast_nonneg _)

end
end Falconer
