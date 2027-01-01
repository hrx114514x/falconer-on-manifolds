import Falconer.RenOSWNearKernel

namespace Falconer
noncomputable section
open Classical Finset Set
open scoped BigOperators
set_option maxHeartbeats 350000

theorem renOSWGenerated_nat (S : Set ℝ) (h₀ : 0 ∈ S) (h₁ : 1 ∈ S) (n : ℕ) :
    (n:ℝ) ∈ renScalarGenerated S n := by
  induction n with
  | zero => simpa [renScalarGenerated] using h₀
  | succ n ih =>
    have h1 : (1:ℝ) ∈ renScalarGenerated S n := renScalarGenerated_mono_stage S (Nat.zero_le _) h₁
    rw [Nat.cast_succ]
    exact Or.inr ⟨n,ih,1,h1,Or.inl rfl⟩

theorem renOSWGenerated_int (S : Set ℝ) (h₀ : 0 ∈ S) (h₁ : 1 ∈ S)
    (N : ℕ) (m : ℤ) (hm : |(m:ℝ)| ≤ (N:ℝ)) :
    (m:ℝ) ∈ renScalarGenerated S (N+1) := by
  by_cases h : 0 ≤ m
  · have he : (m.toNat:ℤ)=m := Int.toNat_of_nonneg h
    have heR : (m.toNat:ℝ)=(m:ℝ) := by exact_mod_cast he
    have H : m.toNat ≤ N := by
      rw [abs_of_nonneg (by exact_mod_cast h),←heR] at hm
      exact_mod_cast hm
    have H' := renScalarGenerated_mono_stage S (show m.toNat ≤ N+1 by omega) (renOSWGenerated_nat S h₀ h₁ m.toNat)
    rwa [heR] at H'
  · have hneg : 0 ≤ -m := by omega
    have he : ((-m).toNat:ℤ)=-m := Int.toNat_of_nonneg hneg
    have hm' : ((-m):ℝ) ≤ (N:ℝ) := by
      rw [abs_of_nonpos (by exact_mod_cast (le_of_not_ge h : m ≤ 0))] at hm
      simpa using hm
    have heR : ((-m).toNat:ℝ)=-(m:ℝ) := by exact_mod_cast he
    have H : (-m).toNat ≤ N := by
      have H' : ((-m).toNat:ℝ) ≤ (N:ℝ) := by rw [heR]; exact hm'
      exact_mod_cast H'
    have H' := renScalarGenerated_mono_stage S H (renOSWGenerated_nat S h₀ h₁ (-m).toNat)
    have hnegmem : (-(m:ℝ)) ∈ renScalarGenerated S N := by rwa [heR] at H'
    exact Or.inr ⟨0,renScalarGenerated_mono_stage S (Nat.zero_le _) h₀,-(m:ℝ),hnegmem,Or.inr (Or.inl (by ring))⟩

/-- Algebraic dimension removal. The signed pivot is large enough
that the original number of projected points remains separated
at exactly the same mesh, despite an approximate kernel relation. -/
theorem renOSW_eliminate {I ι : Type*} [DecidableEq I]
    (T : Finset I) (i : I) (hi : i∈T) (v : I → ℝ)
    (x : ι → I → ℝ) (S : Set ℝ) (j N : ℕ)
    (h₀ : 0∈S) (h₁ : 1∈S) (hxg : ∀p a,x p a∈renScalarGenerated S j)
    {h B : ℝ} (hh : 0<h) (hB : 0≤B) (hx : ∀p a,|x p a|≤B)
    (hp hq : ι) (t : I → ℤ) (ht : ∀a, |(t a:ℝ)|≤N)
    (hrel : let d := fun a => x hp a-x hq a+(t a:ℝ)
     2*B+2≤|d i| ∧ |∑a∈T,v a*d a|<h)
    (hsep : ∀p q,p≠q→h≤|(∑a∈T,v a*x p a)-(∑a∈T,v a*x q a)|) :
    ∃ y : ι → I → ℝ,
      (∀p a,y p a∈renScalarGenerated S (j+N+5)) ∧
      (∀p a,|y p a|≤2*B*(2*B+N)) ∧
      (∀p q,p≠q→h≤|(∑a∈T.erase i,v a*y p a)-(∑a∈T.erase i,v a*y q a)|) := by
  let d := fun a => x hp a-x hq a+(t a:ℝ)
  let D := d i
  let R := ∑a∈T,v a*d a
  let y := fun p a => D*x p a-d a*x p i
  have hd : ∀a,|d a|≤2*B+N := by
    intro a
    exact (abs_add_le _ _).trans (add_le_add (show |x hp a-x hq a|≤2*B by linarith [abs_sub (x hp a) (x hq a),hx hp a,hx hq a]) (ht _))
  have hD : 2*B+2≤|D| := hrel.1
  have hR : |R|<h := hrel.2
  have hxx : ∀p a,x p a∈renScalarGenerated S (j+N+2) := fun p a =>
    renScalarGenerated_mono_stage S (by omega) (hxg p a)
  have hdg (a : I) : d a ∈ renScalarGenerated S (j+N+3) := by
    have hdiff : x hp a-x hq a∈renScalarGenerated S (j+N+2) :=
      renScalarGenerated_mono_stage S (by omega) (show x hp a-x hq a∈renScalarGenerated S (j+1) from Or.inr ⟨_,hxg _ _,_,hxg _ _,Or.inr (Or.inl rfl)⟩)
    have htg := renScalarGenerated_mono_stage S (show N+1≤j+N+2 by omega) (renOSWGenerated_int S h₀ h₁ N (t a) (ht a))
    exact Or.inr ⟨_,hdiff,_,htg,Or.inl rfl⟩
  have hyprod (a b : I) (p : ι) : d a*x p b∈renScalarGenerated S (j+N+4) :=
    Or.inr ⟨_,hdg a,_,renScalarGenerated_mono_stage S (by omega) (hxx p b),Or.inr (Or.inr rfl)⟩
  refine ⟨y,?_,?_,?_⟩
  · intro p a
    exact Or.inr ⟨_,hyprod i a p,_,hyprod a i p,Or.inr (Or.inl rfl)⟩
  · intro p a
    unfold y
    calc
      _ ≤ |D*x p a|+|d a*x p i| := abs_sub _ _
      _ ≤ (2*B+N)*B+(2*B+N)*B := by
        simp only [abs_mul]
        exact add_le_add (mul_le_mul (hd i) (hx _ _) (abs_nonneg _) (by positivity))
          (mul_le_mul (hd a) (hx _ _) (abs_nonneg _) (by positivity))
      _ = _ := by ring
  · intro p q hpq
    have he (p : ι) : (∑a∈T.erase i,v a*y p a) =
        D*(∑a∈T,v a*x p a)-R*x p i := by
      have hz : v i*y p i=0 := by simp [y,D]
      have Hsum : (∑ a∈T,v a*y p a)=D*(∑a∈T,v a*x p a)-R*x p i := by
        unfold y R
        simp only [mul_sub,Finset.sum_sub_distrib,Finset.mul_sum,Finset.sum_mul]
        apply congrArg₂ (·-·)
        · apply Finset.sum_congr rfl
          intro a _
          ring
        · apply Finset.sum_congr rfl
          intro a _
          ring
      rw [←Finset.sum_erase_add _ _ hi,hz,add_zero] at Hsum
      exact Hsum
    rw [he,he]
    let u := (∑a∈T,v a*x p a)-(∑a∈T,v a*x q a)
    let w := x p i-x q i
    have hU : h≤|u| := hsep _ _ hpq
    have hW : |w|≤2*B := by unfold w; linarith [abs_sub (x p i) (x q i),hx p i,hx q i]
    have hK : |D*u|≥(2*B+2)*h := by rw [abs_mul]; exact mul_le_mul hD hU hh.le (by positivity)
    have hErr : |R*w|≤h*(2*B) := by rw [abs_mul]; exact mul_le_mul hR.le hW (abs_nonneg _) hh.le
    have H := abs_sub_le (D*u) (R*w) 0
    simp only [sub_zero] at H
    have H' := abs_add_le (D*u-R*w) (R*w)
    rw [sub_add_cancel] at H'
    have he' : D*(∑a∈T,v a*x p a)-R*x p i-(D*(∑a∈T,v a*x q a)-R*x q i)=D*u-R*w := by unfold u w; ring
    rw [he']
    linarith

end
end Falconer
