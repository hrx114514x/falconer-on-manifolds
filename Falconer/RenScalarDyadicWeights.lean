import Falconer.RenScalarCollisionDecompose

namespace Falconer
noncomputable section
open Finset Set
open scoped BigOperators
open Classical
set_option maxHeartbeats 2000000
variable {ι : Type*} [Fintype ι]

def renDyadicWeightFloor (n : ℕ) : ℝ := ((2:ℝ)^n)⁻¹

theorem renDyadicWeightFloor_pos (n : ℕ) : 0<renDyadicWeightFloor n := by
  unfold renDyadicWeightFloor
  positivity

theorem renDyadicWeightFloor_succ (n : ℕ) :
    renDyadicWeightFloor n = 2*renDyadicWeightFloor (n+1) := by
  unfold renDyadicWeightFloor
  rw [pow_succ,mul_inv_rev]
  ring

/-- Every original nonnegative weight at most one is either in a dyadic
factor-two band or in the single explicitly retained small-weight tail. -/
theorem renDyadicWeight_bin (v : ℝ) (hv : 0≤v) (hv1 : v≤1) (J : ℕ) :
    ∃ j : Fin (J+1),
      if j.val=J then v≤renDyadicWeightFloor J
      else renDyadicWeightFloor (j.val+1)<v ∧ v≤renDyadicWeightFloor j.val := by
  induction J with
  | zero =>
      refine ⟨0,?_⟩
      simpa [renDyadicWeightFloor] using hv1
  | succ J ih =>
      obtain ⟨j,hj⟩ := ih
      by_cases he : j.val=J
      · rw [if_pos he] at hj
        by_cases ht : v≤renDyadicWeightFloor (J+1)
        · refine ⟨⟨J+1,Nat.lt_succ_self _⟩,?_⟩
          simp [ht]
        · refine ⟨⟨J,Nat.lt_succ_of_lt (Nat.lt_succ_self _)⟩,?_⟩
          simp [not_le.mp ht,hj]
      · rw [if_neg he] at hj
        refine ⟨⟨j.val,Nat.lt_succ_of_lt j.isLt⟩,?_⟩
        have hlt := j.isLt
        rw [if_neg (show j.val≠J+1 by omega)]
        exact hj

theorem renDyadicWeight_partition (w : ι→ℝ) (hw : ∀i,0≤w i) (ht : ∑i,w i=1)
    (J : ℕ) :
    ∃ label : ι→Fin (J+1), ∀i,
      if (label i).val=J then w i≤renDyadicWeightFloor J
      else renDyadicWeightFloor ((label i).val+1)<w i ∧
        w i≤renDyadicWeightFloor (label i).val := by
  have H (i : ι) : w i≤1 := by
    rw [←ht]
    exact Finset.single_le_sum (fun j _=>hw j) (Finset.mem_univ i)
  choose label hlabel using fun i=>renDyadicWeight_bin (w i) (hw i) (H i) J
  exact ⟨label,hlabel⟩

theorem renDyadicWeight_tail_mass (w : ι→ℝ) (hw : ∀i,0≤w i) (J : ℕ)
    (label : ι→Fin (J+1)) (hlabel : ∀i,(label i).val=J→w i≤renDyadicWeightFloor J) :
    ∑ i,renMassPart w label ⟨J,Nat.lt_succ_self _⟩ i ≤
      (Fintype.card ι:ℝ)*renDyadicWeightFloor J := by
  calc
    _ ≤ ∑_i : ι,renDyadicWeightFloor J := by
      apply Finset.sum_le_sum
      intro i _
      unfold renMassPart
      split
      · apply hlabel
        exact congrArg Fin.val ‹_›
      · exact (renDyadicWeightFloor_pos J).le
    _ = _ := by simp [nsmul_eq_mul]

theorem renDyadicWeight_class_size (w : ι→ℝ) (J : ℕ)
    (label : ι→Fin (J+1))
    (hlabel : ∀i,if (label i).val=J then w i≤renDyadicWeightFloor J
      else renDyadicWeightFloor ((label i).val+1)<w i ∧ w i≤renDyadicWeightFloor (label i).val)
    (j : Fin (J+1)) (hj : j.val≠J) :
    renDyadicWeightFloor (j.val+1)*(Fintype.card {i : ι // label i=j}:ℝ) ≤
      ∑i,renMassPart w label j i ∧
    (∑i,renMassPart w label j i)≤renDyadicWeightFloor j.val*(Fintype.card {i : ι // label i=j}:ℝ) := by
  let S := Finset.univ.filter (fun i=>label i=j)
  have hS : S.card=Fintype.card {i : ι // label i=j} := by rw [Fintype.card_subtype]
  have Hsum : (∑i,renMassPart w label j i)=∑i∈S,w i := by
    unfold renMassPart S
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro i _
    by_cases Hi : label i=j <;> simp [Hi]
  rw [Hsum,←hS]
  constructor
  · calc
      _ = ∑_i∈S,renDyadicWeightFloor (j.val+1) := by simp [nsmul_eq_mul,mul_comm]
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro i hi
        have h := hlabel i
        rw [(mem_filter.mp hi).2,if_neg hj] at h
        exact h.1.le
  · calc
      _ ≤ ∑_i∈S,renDyadicWeightFloor j.val := by
        apply Finset.sum_le_sum
        intro i hi
        have h := hlabel i
        rw [(mem_filter.mp hi).2,if_neg hj] at h
        exact h.2
      _ = _ := by simp [nsmul_eq_mul,mul_comm]

/-- Averaged original affine collision selects one pair of dyadic
density classes, with a fourth-power loss in the number of classes.
The original multiplier weights may differ from the endpoint law. -/
theorem renAffineCollision_select_classes {κ ω : Type*} [Fintype κ] [Fintype ω] [Nonempty κ]
    (w x : ι→ℝ) (u y : ω→ℝ)
    (hw : ∀i,0≤w i) (hu : ∀j,0≤u j)
    (label : ι→κ) {h L : ℝ} (hh : 0<h)
    (H : L ≤ ∑ j,u j*renCollisionMass (renPairWeight w) (renPairAffine x (y j)) h 0) :
    ∃ p : κ×κ, L ≤
      11*(Fintype.card κ:ℝ)^4*
        (∑ j,u j*renCollisionMass (renPairMassPart w label p) (renPairAffine x (y j)) h 0) := by
  let E := fun p : κ×κ=>∑ j,u j*renCollisionMass (renPairMassPart w label p) (renPairAffine x (y j)) h 0
  obtain ⟨p,_,hmax⟩ := Finset.exists_max_image Finset.univ E Finset.univ_nonempty
  refine ⟨p,?_⟩
  apply H.trans
  calc
    _ ≤ ∑j,u j*(11*(Fintype.card κ:ℝ)^2*
        ∑p,renCollisionMass (renPairMassPart w label p) (renPairAffine x (y j)) h 0) :=
      Finset.sum_le_sum fun j _=>mul_le_mul_of_nonneg_left (renAffineCollision_decompose w x hw label hh (y j)) (hu j)
    _ = 11*(Fintype.card κ:ℝ)^2*(∑p,E p) := by
      simp_rw [E,Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro p _
      apply Finset.sum_congr rfl
      intro j _
      ring
    _ ≤ 11*(Fintype.card κ:ℝ)^2*(∑_q : κ×κ,E p) :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum hmax) (by positivity)
    _ = _ := by simp [Fintype.card_prod,nsmul_eq_mul,pow_succ,E]; ring

end
end Falconer
