import Falconer.RenScalarFiniteFejer

namespace Falconer
noncomputable section
open Finset Set
open scoped BigOperators
open Classical
set_option maxHeartbeats 2000000
variable {ι : Type*} [Fintype ι]

def renFiniteFejerMean (w x : ι→ℝ) (N : ℕ) (t : ℝ) : ℝ :=
  ∑ i, ∑ j, w i*w j*renFiniteFejer N (t-(x i-x j))

/-- Exact finite convolution of a Fejér kernel with the pair-difference
law. This is a direct real-frequency identity and has no decay premise. -/
theorem renFiniteFejerMean_expand (w x : ι→ℝ) (N : ℕ) (t : ℝ) :
    renFiniteFejerMean w x N t =
      (∑ j∈range N,∑ l∈range N,
        Real.cos (((j:ℝ)-(l:ℝ))*t)*‖renFiniteChar w x ((j:ℝ)-(l:ℝ))‖^2)/(N:ℝ) := by
  unfold renFiniteFejerMean
  simp_rw [renFiniteFejer_expand,←mul_div_assoc,←Finset.sum_div,Finset.mul_sum]
  congr 1
  calc
    _ = ∑ i : ι,∑ j∈range N,∑ k : ι,∑ l∈range N,
          w i*w k*Real.cos (((j:ℝ)-(l:ℝ))*(t-(x i-x k))) := by
      apply Finset.sum_congr rfl
      intro i _
      exact Finset.sum_comm
    _ = ∑ j∈range N,∑ i : ι,∑ k : ι,∑ l∈range N,
          w i*w k*Real.cos (((j:ℝ)-(l:ℝ))*(t-(x i-x k))) := Finset.sum_comm
    _ = ∑ j∈range N,∑ i : ι,∑ l∈range N,∑ k : ι,
          w i*w k*Real.cos (((j:ℝ)-(l:ℝ))*(t-(x i-x k))) := by
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.sum_congr rfl
      intro i _
      exact Finset.sum_comm
    _ = ∑ j∈range N,∑ l∈range N,∑ i : ι,∑ k : ι,
          w i*w k*Real.cos (((j:ℝ)-(l:ℝ))*(t-(x i-x k))) := by
      apply Finset.sum_congr rfl
      intro j _
      exact Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.sum_congr rfl
      intro l _
      exact renFiniteChar_pair_cosine w x _ t

/-- Positive Fejér mean: the exact diagonal contributes 1; low
frequency terms are nonnegative on a fixed small interval, and each
high-frequency row costs at most half. -/
theorem renFiniteFejerMean_lower (w x : ι→ℝ) (N : ℕ) (hN : 0 < N)
    {J t : ℝ} (hJ : 0 ≤ J) (hJt : J*|t| ≤ Real.pi/2)
    (hw : ∑ i,w i=1)
    (hTail : ∀ j∈range N,
      ∑ l∈(range N).filter (fun l : ℕ => J < |(j:ℝ)-(l:ℝ)|),
        ‖renFiniteChar w x ((j:ℝ)-(l:ℝ))‖^2  ≤  1/2) :
    1/2  ≤  renFiniteFejerMean w x N t := by
  rw [renFiniteFejerMean_expand]
  apply (le_div_iff₀ (by exact_mod_cast hN : 0 < (N:ℝ))).mpr
  have hrow (j : ℕ) (hj : j∈range N) :
      (1:ℝ)/2  ≤  ∑ l∈range N,
        Real.cos (((j:ℝ)-(l:ℝ))*t)*‖renFiniteChar w x ((j:ℝ)-(l:ℝ))‖^2 := by
    let bad := fun l : ℕ => J < |(j:ℝ)-(l:ℝ)|
    let F := fun l : ℕ => ‖renFiniteChar w x ((j:ℝ)-(l:ℝ))‖^2
    have hterm (l : ℕ) (hl : l∈range N) :
        (if l=j then (1:ℝ) else 0)-(if bad l then F l else 0)  ≤
          Real.cos (((j:ℝ)-(l:ℝ))*t)*F l := by
      by_cases h : l=j
      · subst l
        have hh : ¬bad j := by simp [bad,hJ]
        simp [hh,F,renFiniteChar_zero w x hw]
      · rw [if_neg h]
        by_cases hb : bad l
        · rw [if_pos hb,zero_sub]
          exact (neg_one_mul (F l)).symm.trans_le
            (mul_le_mul_of_nonneg_right (Real.neg_one_le_cos _) (by dsimp [F]; positivity))
        · rw [if_neg hb,sub_zero]
          have H : |((j:ℝ)-(l:ℝ))*t| ≤ Real.pi/2 := by
            rw [abs_mul]
            exact (mul_le_mul_of_nonneg_right (not_lt.mp hb) (abs_nonneg _)).trans hJt
          exact mul_nonneg (Real.cos_nonneg_of_mem_Icc (abs_le.mp H)) (by dsimp [F]; positivity)
    have hs := Finset.sum_le_sum hterm
    rw [Finset.sum_sub_distrib] at hs
    have hone : ∑ l∈range N,(if l=j then (1:ℝ) else 0)=1 := by simp [hj]
    rw [hone,←Finset.sum_filter] at hs
    have ht := hTail j hj
    dsimp [bad,F] at hs
    linarith
  calc
    _ = ∑ _j∈range N,(1:ℝ)/2 := by simp [nsmul_eq_mul]; ring
    _  ≤  _ := Finset.sum_le_sum hrow

/-- An actual support-difference lies close to the target when the
finite Fourier row tails are small. The absence of such a difference
would make the entire nonnegative kernel expectation too small. -/
theorem renFiniteFejer_support_dense (w x : ι→ℝ)
    (N : ℕ) (hN : 0 < N) {J t ρ : ℝ}
    (hJ : 0 ≤ J) (hJt : J*|t| ≤ Real.pi/2)
    (hρ : 0 < ρ) (hsmall : Real.pi^2/((N:ℝ)*ρ^2) ≤ 1/4)
    (hw : ∀ i,0 ≤ w i) (ht : ∑ i,w i=1)
    (hwrap : ∀ i j, |t-(x i-x j)| ≤ Real.pi)
    (hTail : ∀ j∈range N,
      ∑ l∈(range N).filter (fun l : ℕ => J < |(j:ℝ)-(l:ℝ)|),
        ‖renFiniteChar w x ((j:ℝ)-(l:ℝ))‖^2  ≤  1/2) :
    ∃ i j : ι, |t-(x i-x j)| ≤ ρ := by
  by_contra hn
  have hfar (i j : ι) : ρ≤|t-(x i-x j)| := (lt_of_not_ge (fun H => hn ⟨i,j,H⟩)).le
  have hLow := renFiniteFejerMean_lower w x N hN hJ hJt ht hTail
  have hHigh : renFiniteFejerMean w x N t  ≤  1/4 := by
    unfold renFiniteFejerMean
    calc
      _  ≤  ∑ i,∑ j, w i*w j*(1/4:ℝ) := by
        apply Finset.sum_le_sum
        intro i _
        apply Finset.sum_le_sum
        intro j _
        exact mul_le_mul_of_nonneg_left
          ((renFiniteFejer_far N hN hρ (hfar i j) (hwrap i j)).trans hsmall)
          (mul_nonneg (hw i) (hw j))
      _ = _ := by
        simp_rw [mul_assoc,←Finset.mul_sum,←Finset.sum_mul,ht]
        ring
  linarith

end
end Falconer
