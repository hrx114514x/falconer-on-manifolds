import Falconer.RenOSWProjectionOverlap
import Falconer.RenScalarHomogeneousGrowth

namespace Falconer
noncomputable section
open Classical Finset Set
open scoped BigOperators
set_option maxHeartbeats 350000

/-- Explicit integer shifts in two coordinates stay in a bounded projection slab.
This eliminates the general lattice-counting step of Lemma 3.2. -/
def renOSWShift {I : Type*} [DecidableEq I] (i j : I) (v : I → ℝ) (L : ℕ)
    (k : ℕ) (a : I) : ℤ :=
  if a=i then (L:ℤ)*(k:ℤ) else if a=j then -(L:ℤ)*⌊v i*(k:ℝ)/v j⌋ else 0

theorem renOSWShift_projection {I : Type*} [DecidableEq I]
    (T : Finset I) (i j : I) (hi : i ∈ T) (hj : j ∈ T) (hij : i ≠ j)
    (v : I → ℝ) (hvj : 0 < v j) (hvj1 : v j ≤ 1) (L k : ℕ) :
    |∑ a ∈ T,v a*(renOSWShift i j v L k a:ℝ)| ≤ (L:ℝ) := by
  have hsum : (∑ a ∈ T,v a*(renOSWShift i j v L k a:ℝ)) =
      (L:ℝ)*v j*(v i*(k:ℝ)/v j-⌊v i*(k:ℝ)/v j⌋) := by
    rw [←Finset.sum_erase_add _ _ hi]
    have hj' : j ∈ T.erase i := mem_erase.mpr ⟨Ne.symm hij,hj⟩
    rw [←Finset.sum_erase_add _ _ hj']
    have hzero : (∑ a ∈ (T.erase i).erase j,v a*(renOSWShift i j v L k a:ℝ))=0 := by
      apply Finset.sum_eq_zero
      intro a ha
      have ha' := mem_erase.mp ha
      have ha'' := mem_erase.mp ha'.2
      simp [renOSWShift,ha'.1,ha''.1]
    rw [hzero]
    simp only [renOSWShift,if_pos rfl,if_neg (Ne.symm hij),Int.cast_mul,Int.cast_natCast,Int.cast_neg,zero_add]
    field_simp
    ring
  rw [hsum,abs_of_nonneg]
  · calc
      _ ≤ (L:ℝ)*v j*1 := mul_le_mul_of_nonneg_left (by linarith [Int.lt_floor_add_one (v i*(k:ℝ)/v j)]) (by positivity)
      _ ≤ _ := by simpa using mul_le_mul_of_nonneg_left hvj1 (Nat.cast_nonneg L)
  · exact mul_nonneg (by positivity) (sub_nonneg.mpr (Int.floor_le _))

theorem renOSWShift_bound {I : Type*} [DecidableEq I] (i j : I)
    (v : I → ℝ) (hvi : 0 ≤ v i) (hvi1 : v i ≤ 1)
    (hvj : (1/2:ℝ) ≤ v j) (L M : ℕ) (k : Fin M) (a : I) :
    |(renOSWShift i j v L k a:ℝ)| ≤ 2*(L:ℝ)*(M:ℝ) := by
  have hk : (k:ℝ) ≤ (M:ℝ) := by exact_mod_cast k.isLt.le
  have hratio : 0 ≤ v i*(k:ℝ)/v j := by positivity
  have hb : v i*(k:ℝ)/v j ≤ 2*(M:ℝ) := by
    apply (div_le_iff₀ (by linarith : 0 < v j)).mpr
    have H := mul_le_mul_of_nonneg_right hvi1 (show 0 ≤ (k:ℝ) by positivity)
    have H' := mul_le_mul_of_nonneg_left hvj (show 0 ≤ 2*(M:ℝ) by positivity)
    nlinarith
  unfold renOSWShift
  split_ifs
  · push_cast
    rw [abs_of_nonneg (by positivity)]
    nlinarith only [mul_le_mul_of_nonneg_left hk (Nat.cast_nonneg L),
      show 0 ≤ (L:ℝ)*(M:ℝ) by positivity]
  · push_cast
    rw [neg_mul,abs_neg,abs_of_nonneg]
    · have H := (Int.floor_le (v i*(k:ℝ)/v j)).trans hb
      exact (mul_le_mul_of_nonneg_left H (Nat.cast_nonneg L)).trans_eq (by ring)
    · exact mul_nonneg (Nat.cast_nonneg L) (by exact_mod_cast Int.floor_nonneg.mpr hratio)
  · simp only [Int.cast_zero,abs_zero]
    positivity

/-- Relation from two distinct integer translates; one specified
coordinate can be forced large, with no rotation or lattice-volume lemma. -/
theorem renOSW_near_kernel {I ι : Type*} [DecidableEq I] [Fintype ι]
    (T : Finset I) (i j : I) (hi : i∈T) (hj : j∈T) (hij : i≠j)
    (v : I → ℝ) (hv : ∀a∈T,(1/2:ℝ) ≤ v a ∧ v a ≤ 1)
    (x : ι → I → ℝ) (L M : ℕ) {h B : ℝ}
    (hh : 0 < h) (hB : 0 ≤ B) (hL : 4*B+2 ≤ (L:ℝ))
    (hx : ∀p a, |x p a| ≤ B)
    (hsep : ∀p q, p≠q → h ≤ |(∑ a∈T,v a*x p a)-(∑ a∈T,v a*x q a)|)
    (hlarge : 2*((T.card:ℝ)*B+L)/h+2 < (M:ℝ)*(Fintype.card ι:ℝ)) :
    ∃ p q : ι, ∃ k l : Fin M, k ≠ l ∧
      let t := fun a => renOSWShift i j v L k a-renOSWShift i j v L l a
      let d := fun a => x p a-x q a+(t a:ℝ)
      2*B+2 ≤ |d i| ∧
      (∀a, |(t a:ℝ)| ≤ 4*(L:ℝ)*(M:ℝ)) ∧
      |∑a∈T,v a*d a| < h := by
  let proj := fun p => ∑a∈T,v a*x p a
  let off := fun k : Fin M => ∑a∈T,v a*(renOSWShift i j v L k a:ℝ)
  have hp : ∀p, |proj p| ≤ (T.card:ℝ)*B := by
    intro p
    apply (Finset.abs_sum_le_sum_abs ..).trans
    calc
      _ ≤ ∑_a∈T,B := by
        apply Finset.sum_le_sum
        intro a ha
        rw [abs_mul,abs_of_nonneg (by linarith [(hv a ha).1])]
        calc
          _ ≤ 1*B := mul_le_mul ((hv a ha).2) (hx _ _) (abs_nonneg _) (by linarith [(hv a ha).1])
          _ = _ := one_mul _
      _ = _ := by simp [nsmul_eq_mul]
  have hoff : ∀k,|off k|≤(L:ℝ) := fun k => renOSWShift_projection T i j hi hj hij v
    (by linarith [(hv j hj).1]) (hv j hj).2 L k
  obtain ⟨k,l,hkl,p,q,H⟩ := renOSW_translated_projection_overlap proj M off hh
    (by positivity) (Nat.cast_nonneg L) hp hoff hsep hlarge
  refine ⟨p,q,k,l,hkl,?_⟩
  dsimp only
  have ht (a : I) : |((renOSWShift i j v L k a-renOSWShift i j v L l a:ℤ):ℝ)| ≤
      4*(L:ℝ)*(M:ℝ) := by
    push_cast
    have Hk := renOSWShift_bound i j v (by linarith [(hv i hi).1]) (hv i hi).2 (hv j hj).1 L M k a
    have Hl := renOSWShift_bound i j v (by linarith [(hv i hi).1]) (hv i hi).2 (hv j hj).1 L M l a
    linarith [(abs_sub _ _).trans (add_le_add Hk Hl)]
  refine ⟨?_,ht,?_⟩
  · have Hk : |((k:ℕ):ℝ)-((l:ℕ):ℝ)| ≥ 1 := by
      have hne : (k:ℕ)≠(l:ℕ) := fun e => hkl (Fin.ext e)
      rcases lt_or_gt_of_ne hne with hlt|hgt
      · have H0 : (k:ℝ) ≤ (l:ℝ) := by exact_mod_cast hlt.le
        rw [abs_of_nonpos (sub_nonpos.mpr H0)]
        have H' : (k:ℝ)+1≤(l:ℝ) := by exact_mod_cast hlt
        linarith
      · have H0 : (l:ℝ) ≤ (k:ℝ) := by exact_mod_cast hgt.le
        rw [abs_of_nonneg (sub_nonneg.mpr H0)]
        have H' : (l:ℝ)+1≤(k:ℝ) := by exact_mod_cast hgt
        linarith
    have Hbig : (L:ℝ) ≤ |(L:ℝ)*((k:ℝ)-(l:ℝ))| := by rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg L)]; nlinarith
    simp only [renOSWShift,if_pos rfl,if_true,Int.cast_sub,Int.cast_mul,Int.cast_natCast]
    rw [←mul_sub]
    have H' := abs_add_le (x p i-x q i+(L:ℝ)*((k:ℝ)-(l:ℝ))) (-(x p i-x q i))
    rw [show x p i-x q i+(L:ℝ)*((k:ℝ)-(l:ℝ)) + -(x p i-x q i) =
      (L:ℝ)*((k:ℝ)-(l:ℝ)) by ring,abs_neg] at H'
    have Hsmall := (abs_sub (x p i) (x q i)).trans (add_le_add (hx p i) (hx q i))
    linarith
  · push_cast
    have H' : (∑ a ∈ T,v a*(x p a-x q a+((renOSWShift i j v L k a:ℝ)-(renOSWShift i j v L l a:ℝ)))) =
        proj p+off k-(proj q+off l) := by
      simp [proj,off,mul_add,mul_sub,Finset.sum_add_distrib,Finset.sum_sub_distrib]
      ring
    rw [H']
    exact H

end
end Falconer
