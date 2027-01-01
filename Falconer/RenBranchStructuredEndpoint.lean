import Falconer.RenBranchStructuredArbitrary

namespace Falconer
noncomputable section
open Classical Finset Set
open scoped BigOperators

/-- Actual forward endpoints for alternating complementary gaps and
high contacts, followed by the bounded trimmed terminal remainder. -/
def renStructuredForwardEndpoint (N n : ℕ) (a b : ℕ→ℕ) (j : ℕ) : ℕ :=
  if j=2*n+2 then N else if j%2=1 then a (j/2)
  else if j=0 then 0 else b (j/2-1)

theorem renStructuredForwardEndpoint_gap
    (N n : ℕ) (a b : ℕ→ℕ) (i : ℕ) (hi : i ≤ n) :
    renStructuredForwardEndpoint N n a b (2*i)=(if i=0 then 0 else b (i-1)) ∧
    renStructuredForwardEndpoint N n a b (2*i+1)=a i := by
  have h1 : 2*i≠2*n+2 := by omega
  have h2 : 2*i+1≠2*n+2 := by omega
  simp [renStructuredForwardEndpoint,h1,h2,show (2*i)%2=0 by omega,
    show (2*i+1)%2=1 by omega,show (2*i)/2=i by omega,show (2*i+1)/2=i by omega]
  omega

theorem renStructuredForwardEndpoint_high
    (N n : ℕ) (a b : ℕ→ℕ) (i : ℕ) (hi : i<n) :
    renStructuredForwardEndpoint N n a b (2*i+1)=a i ∧
    renStructuredForwardEndpoint N n a b (2*i+2)=b i := by
  refine ⟨(renStructuredForwardEndpoint_gap N n a b i hi.le).2,?_⟩
  have hh := (renStructuredForwardEndpoint_gap N n a b (i+1) (by omega)).1
  simpa [show 2*(i+1)=2*i+2 by omega] using hh

theorem renStructuredForwardEndpoint_tail
    (N N' n : ℕ) (a b : ℕ→ℕ) (ha : a n=N') :
    renStructuredForwardEndpoint N n a b (2*n+1)=N' ∧
    renStructuredForwardEndpoint N n a b (2*n+2)=N := by
  exact ⟨(renStructuredForwardEndpoint_gap N n a b n le_rfl).2.trans ha,by simp [renStructuredForwardEndpoint]⟩

theorem renStructuredForwardEndpoint_monotone
    (N N' n : ℕ) (a b : ℕ→ℕ) (hN : N' ≤ N) (ha : a n=N')
    (horder : ∀ i<n,a i<b i ∧ b i ≤ N' ∧ b i ≤ a (i+1))
    (hgap : ∀ i ≤ n,(if i=0 then 0 else b (i-1)) ≤ a i) :
    ∀ j<2*n+2,renStructuredForwardEndpoint N n a b j ≤ renStructuredForwardEndpoint N n a b (j+1) := by
  intro j hj
  by_cases he : j=2*n+1
  · subst j
    have H := renStructuredForwardEndpoint_tail N N' n a b ha
    rw [show 2*n+1+1=2*n+2 by omega,H.1,H.2]
    exact hN
  by_cases hpar : j%2=0
  · let i := j/2
    have hi : i ≤ n := by unfold i; omega
    have H := renStructuredForwardEndpoint_gap N n a b i hi
    have hj' : j=2*i := by unfold i; omega
    rw [hj',H.1,H.2]
    exact hgap i hi
  · let i := j/2
    have hi : i<n := by unfold i; omega
    have H := renStructuredForwardEndpoint_high N n a b i hi
    have hj' : j=2*i+1 := by unfold i; omega
    rw [hj',show 2*i+1+1=2*i+2 by omega,H.1,H.2]
    exact (horder i hi).1.le

theorem renStructuredForwardEndpoint_initial
    (N n : ℕ) (a b : ℕ→ℕ) : renStructuredForwardEndpoint N n a b 0=0 := by
  simpa using (renStructuredForwardEndpoint_gap N n a b 0 (Nat.zero_le _)).1

theorem renStructuredForwardEndpoint_final
    (N n : ℕ) (a b : ℕ→ℕ) : renStructuredForwardEndpoint N n a b (2*n+2)=N := by
  simp [renStructuredForwardEndpoint]

/-- Descending actual branch cuts are the reflected forward interval
endpoints; each high, gap and remainder retains exactly its own labels. -/
theorem renStructuredCut_monotone (N N' n : ℕ) (a b : ℕ→ℕ)
    (hN : N' ≤ N) (ha : a n=N')
    (horder : ∀ i<n,a i<b i ∧ b i ≤ N' ∧ b i ≤ a (i+1))
    (hgap : ∀ i ≤ n,(if i=0 then 0 else b (i-1)) ≤ a i) :
    let c := fun j=>N-renStructuredForwardEndpoint N n a b j
    c 0=N ∧ c (2*n+2)=0 ∧ ∀ j<2*n+2,c (j+1) ≤ c j := by
  dsimp only
  rw [renStructuredForwardEndpoint_initial,renStructuredForwardEndpoint_final,Nat.sub_zero,Nat.sub_self]
  exact ⟨rfl,rfl,fun j hj=>Nat.sub_le_sub_left (renStructuredForwardEndpoint_monotone N N' n a b hN ha horder hgap j hj) _⟩

end
end Falconer
