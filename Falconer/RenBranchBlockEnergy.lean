import Falconer.RenBranchSlopeEnergy

namespace Falconer
noncomputable section
open Classical Finset
open scoped BigOperators

/-- Finite block sums on the original consecutive index range. -/
theorem renBranch_sum_range_blocks {α : Type*} [AddCommMonoid α] (f : ℕ→α) (m r : ℕ) :
    ∑ i∈Finset.range m,∑ j∈Finset.range r,f (i*r+j) =
      ∑ i∈Finset.range (m*r),f i := by
  induction m with
  | zero => simp
  | succ m ih =>
      rw [Finset.sum_range_succ,ih,Nat.succ_mul,Finset.sum_range_add]

theorem renBranch_sum_step_telescoping (f : ℕ→ℝ) (a l k : ℕ) :
    ∑ i∈Finset.range k,(f (a+(i+1)*l)-f (a+i*l))=f (a+k*l)-f a := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [Finset.sum_range_succ,ih]
      ring

def renBranchBlockSlope (f : ℕ→ℝ) (l i : ℕ) : ℝ :=
  (f ((i+1)*l)-f (i*l))/(l:ℝ)

def renBranchBlockEnergy (f : ℕ→ℝ) (l m : ℕ) : ℝ :=
  ∑ i∈Finset.range m,(l:ℝ)*(renBranchBlockSlope f l i)^2

/-- A parent chord slope is exactly the average of the child chord
slopes. This is the genuine branching path, not an auxiliary curve. -/
theorem renBranchBlock_average (f : ℕ→ℝ) (l r i : ℕ) (hl : 0<l) (hr : 0<r) :
    renBranchSlopeMean (Finset.range r) (fun _=>(l:ℝ))
      (fun j=>renBranchBlockSlope f l (i*r+j))=renBranchBlockSlope f (r*l) i := by
  have hl' : 0<(l:ℝ) := by exact_mod_cast hl
  have hr' : 0<(r:ℝ) := by exact_mod_cast hr
  unfold renBranchSlopeMean renBranchBlockSlope
  have hnum : (∑ j∈Finset.range r,(l:ℝ)*
      ((f ((i*r+j+1)*l)-f ((i*r+j)*l))/(l:ℝ)))=
      f ((i+1)*(r*l))-f (i*(r*l)) := by
    calc
      _ = ∑ j∈Finset.range r,(f (i*(r*l)+(j+1)*l)-f (i*(r*l)+j*l)) := by
        apply Finset.sum_congr rfl
        intro j hj
        rw [mul_div_cancel₀ _ hl'.ne']
        congr 1 <;> congr 1 <;> ring
      _ = _ := by rw [renBranch_sum_step_telescoping]; congr 1 <;> congr 1 <;> ring
  rw [hnum,Finset.sum_const,Finset.card_range,nsmul_eq_mul,Nat.cast_mul]

/-- A bad original block costs variance energy at its actual
subdivision node. Summing over all blocks gives the true total length
bound for one deterministic refinement. -/
theorem renBranchBlock_energy_increment (f : ℕ→ℝ) (l r m : ℕ)
    (hl : 0<l) (hr : 0<r) (ε : ℝ) (hε : 0≤ε) :
    let L := r*l
    let B := (Finset.range m).filter (fun i=>∃ k ≤ r,
      ε*(L:ℝ)≤|f (i*L+k*l)-f (i*L)-renBranchBlockSlope f L i*(k:ℝ)*l|)
    ε^2*(B.card:ℝ)*L ≤ renBranchBlockEnergy f l (m*r)-renBranchBlockEnergy f L m := by
  dsimp only
  let L := r*l
  let B := (Finset.range m).filter (fun i=>∃ k≤r,
      ε*(L:ℝ)≤|f (i*L+k*l)-f (i*L)-renBranchBlockSlope f L i*(k:ℝ)*l|)
  have hl' : 0<(l:ℝ) := by exact_mod_cast hl
  have hr' : 0<(r:ℝ) := by exact_mod_cast hr
  have hL : 0<(L:ℝ) := by unfold L; push_cast; positivity
  let E := fun i=>∑ j∈Finset.range r,(l:ℝ)*
    (renBranchBlockSlope f l (i*r+j)-renBranchBlockSlope f L i)^2
  have hE (i : ℕ) : 0≤E i := Finset.sum_nonneg fun j hj=>by positivity
  have hlen : ∑ _j∈Finset.range r,(l:ℝ)=(L:ℝ) := by simp [L,nsmul_eq_mul]
  have hEq (i : ℕ) : E i=
      (∑ j∈Finset.range r,(l:ℝ)*(renBranchBlockSlope f l (i*r+j))^2)-
        (L:ℝ)*(renBranchBlockSlope f L i)^2 := by
    have hh := renBranchSlope_variance (Finset.range r) (fun _=>(l:ℝ))
      (fun j=>renBranchBlockSlope f l (i*r+j)) (by rwa [hlen])
    dsimp only at hh
    rw [renBranchBlock_average f l r i hl hr,hlen] at hh
    exact hh
  have hBad (i : ℕ) (hi : i∈B) : ε^2*(L:ℝ)≤E i := by
    obtain ⟨k,hk,hdev⟩ := (Finset.mem_filter.mp hi).2
    have hsum : ∑ j∈Finset.range k,(l:ℝ)*
        (renBranchBlockSlope f l (i*r+j)-renBranchBlockSlope f L i)=
      f (i*L+k*l)-f (i*L)-renBranchBlockSlope f L i*(k:ℝ)*l := by
      calc
        _ = ∑ j∈Finset.range k,
            (f (i*L+(j+1)*l)-f (i*L+j*l)-(l:ℝ)*renBranchBlockSlope f L i) := by
          apply Finset.sum_congr rfl
          intro j hj
          rw [mul_sub,renBranchBlockSlope,mul_div_cancel₀ _ hl'.ne']
          unfold L
          congr 1
          congr 1 <;> congr 1 <;> ring
        _ = _ := by
          rw [Finset.sum_sub_distrib,renBranch_sum_step_telescoping,Finset.sum_const,Finset.card_range,nsmul_eq_mul]
          ring
    have hdev' : ε*(∑ _j∈Finset.range r,(l:ℝ))≤|∑ j∈Finset.range k,(l:ℝ)*
      (renBranchBlockSlope f l (i*r+j)-renBranchSlopeMean (Finset.range r)
        (fun _=>(l:ℝ)) (fun j=>renBranchBlockSlope f l (i*r+j)))| := by
      rw [hlen,renBranchBlock_average f l r i hl hr,hsum]
      exact hdev
    have H := renBranchSlope_deviation_energy (Finset.range r) (Finset.range k)
      (fun _=>(l:ℝ)) (fun j=>renBranchBlockSlope f l (i*r+j))
      (Finset.range_mono hk) (fun _ _=>hl'.le) (by rwa [hlen]) ε hε hdev'
    rw [hlen,renBranchBlock_average f l r i hl hr,←hEq i] at H
    exact H
  have htotal : ∑ i∈Finset.range m,E i≤renBranchBlockEnergy f l (m*r)-renBranchBlockEnergy f L m := by
    simp_rw [hEq]
    rw [Finset.sum_sub_distrib,renBranch_sum_range_blocks (fun j=>(l:ℝ)*(renBranchBlockSlope f l j)^2) m r]
    exact le_rfl
  change ε^2*(B.card:ℝ)*L ≤ _
  calc
    _ = ∑ _i∈B,ε^2*(L:ℝ) := by rw [Finset.sum_const,nsmul_eq_mul]; ring
    _ ≤ ∑ i∈B,E i := Finset.sum_le_sum hBad
    _ ≤ ∑ i∈Finset.range m,E i := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (fun i _ _=>hE i)
    _ ≤ _ := htotal

end
end Falconer
