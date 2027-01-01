import Falconer.RenScalarMixedIteration

namespace Falconer
noncomputable section
open Finset Set
open scoped BigOperators
open Classical
set_option maxHeartbeats 2000000
variable {ι κ : Type*} [Fintype ι] [Fintype κ]

def renFiniteBallMass (w x : ι→ℝ) (r c : ℝ) :=
  ∑ i, if |x i-c|≤r then w i else 0

theorem renFiniteBallMass_affine_product (w x : ι→ℝ) (u a b : κ→ℝ)
    (hw : ∀i,0≤w i) (hu : ∀j,0≤u j) (ht : ∑j,u j=1)
    {r R a₀ C : ℝ} (hr : 0≤r) (ha₀ : 0<a₀) (hR : r/a₀≤R)
    (ha : ∀j,a₀≤|a j|) (hball : ∀c,renFiniteBallMass w x R c≤C) (c : ℝ) :
    renFiniteBallMass (fun p : κ×ι=>u p.1*w p.2) (fun p=>a p.1*x p.2+b p.1) r c≤C := by
  unfold renFiniteBallMass
  rw [Fintype.sum_prod_type]
  calc
    _ ≤ ∑j,u j*renFiniteBallMass w x R ((c-b j)/a j) := by
      apply Finset.sum_le_sum
      intro j _
      unfold renFiniteBallMass
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro i _
      by_cases H : |a j*x i+b j-c|≤r
      · have hja : 0 < |a j| := ha₀.trans_le (ha j)
        have e : a j*x i+b j-c=a j*(x i-(c-b j)/a j) := by
          field_simp [abs_pos.mp hja]
          ring
        rw [e,abs_mul] at H
        have H' : |x i-(c-b j)/a j|≤R := by
          apply le_trans _ hR
          apply (le_div_iff₀ ha₀).mpr
          nlinarith [mul_le_mul_of_nonneg_right (ha j) (abs_nonneg (x i-(c-b j)/a j))]
        simp [show |a j*x i+b j-c|≤r by rw [e,abs_mul]; exact H,H']
      · rw [if_neg H]
        split
        · exact mul_nonneg (hu j) (hw i)
        · simp
    _ ≤ ∑j,u j*C := Finset.sum_le_sum fun j _=>mul_le_mul_of_nonneg_left (hball _) (hu j)
    _ = _ := by rw [←Finset.sum_mul,ht,one_mul]

theorem renFiniteBallMass_pairProd (w x : ι→ℝ) (hw : ∀i,0≤w i) (ht : ∑i,w i=1)
    {r R a₀ C : ℝ} (hr : 0≤r) (ha₀ : 0<a₀) (hR : r/a₀≤R)
    (ha : ∀i,a₀≤|x i|) (hball : ∀c,renFiniteBallMass w x R c≤C) (c : ℝ) :
    renFiniteBallMass (renPairWeight w) (renPairProd x) r c ≤ C := by
  simpa only [renPairWeight,renPairProd,add_zero] using
    renFiniteBallMass_affine_product w x w x (fun _=>0) hw hw ht hr ha₀ hR ha hball c

theorem renFiniteBallMass_pairDiff (w x : ι→ℝ) (hw : ∀i,0≤w i) (ht : ∑i,w i=1)
    {r C : ℝ} (hr : 0≤r)
    (hball : ∀c,renFiniteBallMass w x r c≤C) (c : ℝ) :
    renFiniteBallMass (renPairWeight w) (renPairDiff x) r c ≤ C := by
  simpa only [renPairWeight,renPairDiff,neg_mul,one_mul,sub_eq_add_neg,add_comm] using
    renFiniteBallMass_affine_product w x w (fun _=>-1) x hw hw ht hr
      (a₀:=1) (by norm_num) (by simp) (by simp) hball c

/-- For a nonempty finite sum, condition on all but its first original
factor. The original ball-mass bound is preserved with no loss. -/
theorem renFiniteBallMass_sum (w x : ι→ℝ) (hw : ∀i,0≤w i) (ht : ∑i,w i=1)
    (n : ℕ) {r C : ℝ} (hr : 0≤r)
    (hball : ∀c,renFiniteBallMass w x r c≤C) (c : ℝ) :
    renFiniteBallMass (renFiniteSumWeight w (n+1)) (renFiniteSumValue x (n+1)) r c≤C := by
  let e := Fin.consEquiv (fun _ : Fin (n+1)=>ι)
  have H (p : ι × (Fin n→ι)) : renFiniteSumWeight w (n+1) (e p)=w p.1*renFiniteSumWeight w n p.2 := by
    unfold renFiniteSumWeight
    rw [Fin.prod_univ_succ]
    rfl
  have H' (p : ι × (Fin n→ι)) : renFiniteSumValue x (n+1) (e p)=x p.1+renFiniteSumValue x n p.2 := by
    unfold renFiniteSumValue
    rw [Fin.sum_univ_succ]
    rfl
  unfold renFiniteBallMass
  have he := Fintype.sum_equiv e (fun p=>if |renFiniteSumValue x (n+1) (e p)-c|≤r then renFiniteSumWeight w (n+1) (e p) else 0) (fun p=>if |renFiniteSumValue x (n+1) p-c|≤r then renFiniteSumWeight w (n+1) p else 0) (fun _=>rfl)
  rw [←he]
  simp_rw [H,H']
  rw [Fintype.sum_prod_type,Finset.sum_comm]
  calc
    _ ≤ ∑p,renFiniteSumWeight w n p*renFiniteBallMass w x r (c-renFiniteSumValue x n p) := by
      apply Finset.sum_le_sum
      intro p _
      unfold renFiniteBallMass
      rw [Finset.mul_sum]
      apply le_of_eq
      apply Finset.sum_congr rfl
      intro i _
      rw [show x i+renFiniteSumValue x n p-c=x i-(c-renFiniteSumValue x n p) by ring]
      split <;> simp_all [mul_comm]
    _ ≤ ∑p,renFiniteSumWeight w n p*C :=
      Finset.sum_le_sum fun p _=>mul_le_mul_of_nonneg_left (hball _) (renFiniteSumWeight_nonneg w hw n p)
    _ = _ := by rw [←Finset.sum_mul,renFiniteSumWeight_total w ht,one_mul]

theorem renFiniteBallMass_mix (u x : ι→ℝ) (v y : κ→ℝ) (r c : ℝ) :
    renFiniteBallMass (renMixWeight u v) (renMixValue x y) r c =
      (renFiniteBallMass u x r c+renFiniteBallMass v y r c)/2 := by
  unfold renFiniteBallMass
  rw [Fintype.sum_sum_type,add_div,Finset.sum_div,Finset.sum_div]
  congr 1
  · apply Finset.sum_congr rfl
    intro i _
    simp only [renMixWeight,renMixValue,Sum.elim_inl]
    split <;> simp
  · apply Finset.sum_congr rfl
    intro i _
    simp only [renMixWeight,renMixValue,Sum.elim_inr]
    split <;> simp

end
end Falconer
