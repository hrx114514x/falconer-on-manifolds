import Falconer.RenBranchBlockEnergy

namespace Falconer
noncomputable section
open Classical Finset
open scoped BigOperators

def renBranchBadBlocks (f : ℕ→ℝ) (l r m : ℕ) (ε : ℝ) : Finset ℕ :=
  (Finset.range m).filter (fun i=>∃ k ≤ r,
    ε*((r*l:ℕ):ℝ)≤|f (i*(r*l)+k*l)-f (i*(r*l))-renBranchBlockSlope f (r*l) i*(k:ℝ)*l|)

theorem renBranchBlockSlope_bounds (f : ℕ→ℝ) (d : ℝ) (l i : ℕ) (hl : 0<l)
    (hLip : ∀ a b:ℕ,a ≤ b → 0≤f b-f a ∧ f b-f a≤d*((b:ℝ)-a)) :
    0≤renBranchBlockSlope f l i ∧ renBranchBlockSlope f l i≤d := by
  have hl' : 0<(l:ℝ) := by exact_mod_cast hl
  have hh := hLip (i*l) ((i+1)*l) (Nat.mul_le_mul_right l (Nat.le_succ i))
  unfold renBranchBlockSlope
  constructor
  · exact div_nonneg hh.1 hl'.le
  · apply (div_le_iff₀ hl').mpr
    convert hh.2 using 1 <;> push_cast <;> ring

theorem renBranchBlockEnergy_bounds (f : ℕ→ℝ) (d : ℝ) (l m : ℕ) (hl : 0<l) (hd : 0≤d)
    (hLip : ∀ a b:ℕ,a ≤ b → 0≤f b-f a ∧ f b-f a≤d*((b:ℝ)-a)) :
    0≤renBranchBlockEnergy f l m ∧ renBranchBlockEnergy f l m≤(l:ℝ)*m*d^2 := by
  unfold renBranchBlockEnergy
  constructor
  · exact Finset.sum_nonneg fun i hi=>by positivity
  · calc
      _ ≤ ∑ _i∈Finset.range m,(l:ℝ)*d^2 := by
        apply Finset.sum_le_sum
        intro i hi
        have hs := renBranchBlockSlope_bounds f d l i hl hLip
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs.1 hs.2 _) (Nat.cast_nonneg _)
      _ = _ := by simp [nsmul_eq_mul]; ring

/-- One of a fixed finite number of actual equal-grid refinements has
small total nonlinear block depth. The minimal possible good block
length is a fixed fraction of the original total depth, independent
of that depth. -/
theorem renBranchBlock_choose_level (f : ℕ→ℝ) (d ε : ℝ) (l r m : ℕ)
    (hl : 0<l) (hr : 0<r) (hm : 0<m) (hd : 0≤d) (hε : 0<ε)
    (hLip : ∀ a b:ℕ,a ≤ b → 0≤f b-f a ∧ f b-f a≤d*((b:ℝ)-a)) :
    ∃ j < m,
      let L := l*r^(m-j)
      let B := renBranchBadBlocks f (l*r^(m-j-1)) r (r^j) ε
      (B.card:ℝ)*L≤d^2*((l*r^m:ℕ):ℝ)/((m:ℝ)*ε^2) := by
  let E := fun j=>renBranchBlockEnergy f (l*r^(m-j)) (r^j)
  have h0 : 0≤E 0 := (renBranchBlockEnergy_bounds f d _ _ (by positivity) hd hLip).1
  have hM : E m≤d^2*((l*r^m:ℕ):ℝ) := by
    have hh := (renBranchBlockEnergy_bounds f d (l*r^(m-m)) (r^m) (by positivity) hd hLip).2
    exact hh.trans_eq (by simp; push_cast; ring)
  obtain ⟨j,hjm,hinc⟩ := renBranchSlope_small_increment E m _ hm h0 hM
  let L := l*r^(m-j)
  let w := l*r^(m-j-1)
  let B := renBranchBadBlocks f w r (r^j) ε
  have hL : r*w=L := by
    calc
      _ = l*r^((m-j-1)+1) := by unfold w; rw [pow_succ]; ring
      _ = _ := by unfold L; congr 2 <;> omega
  have hY : (r^j)*r=r^(j+1) := (pow_succ _ _).symm
  have hw : 0<w := by positivity
  have hE' : renBranchBlockEnergy f w (r^j*r)-renBranchBlockEnergy f (r*w) (r^j)=E (j+1)-E j := by
    unfold E
    rw [hY,hL,show m-(j+1)=m-j-1 by omega]
  have hh := renBranchBlock_energy_increment f w r (r^j) hw hr ε hε.le
  change ε^2*(B.card:ℝ)*(r*w:ℕ)≤_ at hh
  rw [hE',hL] at hh
  have hm' : 0<(m:ℝ) := by exact_mod_cast hm
  have hε2 : 0<ε^2 := sq_pos_of_pos hε
  refine ⟨j,hjm,?_⟩
  change (B.card:ℝ)*L≤_
  apply (le_div_iff₀ (mul_pos hm' hε2)).mpr
  have hmul := mul_le_mul_of_nonneg_right (hh.trans hinc) hm'.le
  rw [div_mul_cancel₀ _ hm'.ne'] at hmul
  convert hmul using 1 <;> ring

/-- For every actual integer position of a nonbad block, the chord
deviation is ≤2ε times its length. The error between adjacent tested
nodes costs at most d times the true child length. -/
theorem renBranchBlock_good_linear (f : ℕ→ℝ) (d ε : ℝ) (l r m i : ℕ)
    (hl : 0<l) (hr : 0<r) (hd : 0≤d) (hε : 0<ε) (hres : d≤ε*r)
    (hLip : ∀ a b:ℕ,a ≤ b → 0≤f b-f a ∧ f b-f a≤d*((b:ℝ)-a))
    (hi : i<m) (hGood : i∉renBranchBadBlocks f l r m ε)
    (x : ℕ) (hx : i*(r*l)≤x) (hx' : x≤(i+1)*(r*l)) :
    |f x-f (i*(r*l))-renBranchBlockSlope f (r*l) i*((x:ℝ)-i*(r*l:ℕ))|≤2*ε*((r*l:ℕ):ℝ) := by
  let L := r*l
  let a := i*L
  let k := (x-a)/l
  let y := a+k*l
  let s := renBranchBlockSlope f L i
  have hl' : 0<(l:ℝ) := by exact_mod_cast hl
  have hL : 0<L := Nat.mul_pos hr hl
  change a≤x at hx
  change x≤(i+1)*L at hx'
  rw [Nat.add_mul,one_mul] at hx'
  change x≤a+L at hx'
  have hk : k≤r := by
    unfold k
    apply (Nat.div_le_iff_le_mul hl).mpr
    have H : x-a≤r*l := by
      change x-a≤L
      omega
    omega
  have hay : a≤y := by unfold y; omega
  have hyx : y≤x := by
    have H : k*l≤x-a := Nat.div_mul_le_self (x-a) l
    change a+k*l≤x
    omega
  have hxy : x<y+l := by
    have H := Nat.mod_lt (x-a) hl
    have E := Nat.mod_add_div (x-a) l
    rw [mul_comm l] at E
    change (x-a)%l+k*l=x-a at E
    change x<a+k*l+l
    omega
  have hnode : |f y-f a-s*((y:ℝ)-a)|≤ε*(L:ℝ) := by
    have hh : ¬ε*(L:ℝ)≤|f (i*L+k*l)-f (i*L)-s*(k:ℝ)*l| := by
      intro H
      exact hGood (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi,⟨k,hk,H⟩⟩)
    apply (lt_of_not_ge hh).le.trans_eq'
    unfold y a
    push_cast
    congr 1
    ring
  have hs := renBranchBlockSlope_bounds f d L i hL hLip
  have hxyR : 0≤(x:ℝ)-y := sub_nonneg.mpr (by exact_mod_cast hyx)
  have hlocal : |f x-f y-s*((x:ℝ)-y)|≤d*l := by
    have hh := hLip y x hyx
    have hsl := mul_le_mul_of_nonneg_right hs.2 hxyR
    have hsy := mul_nonneg hs.1 hxyR
    have hdiff : (x:ℝ)-y≤l := by
      have H : (x:ℝ)≤(y:ℝ)+l := by exact_mod_cast (show x≤y+l by omega)
      linarith
    apply (abs_le.mpr ⟨?_,?_⟩)
    · have H := mul_le_mul_of_nonneg_left hdiff hd
      linarith only [hh.1,hsl,H]
    · have H := mul_le_mul_of_nonneg_left hdiff hd
      linarith only [hh.2,hsy,H]
  have hlast : d*l≤ε*(L:ℝ) := by
    unfold L
    push_cast
    exact (mul_le_mul_of_nonneg_right hres hl'.le).trans_eq (by ring)
  rw [←Nat.cast_mul]
  change |f x-f a-s*((x:ℝ)-a)|≤2*ε*L
  rw [show f x-f a-s*((x:ℝ)-a)=(f y-f a-s*((y:ℝ)-a))+(f x-f y-s*((x:ℝ)-y)) by ring]
  exact (abs_add_le _ _).trans (by linarith only [hnode,hlocal,hlast])

end
end Falconer
