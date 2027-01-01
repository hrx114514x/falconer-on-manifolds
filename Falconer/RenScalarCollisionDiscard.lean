import Falconer.RenScalarMixedEnergy
import Falconer.RenScalarMixedFrostman

namespace Falconer
noncomputable section
open Finset Set
open scoped BigOperators
open Classical
set_option maxHeartbeats 2000000
variable {ι : Type*} [Fintype ι]

/-- Conditioning on the original second summands pays only one
translated collision estimate; this controls all multipliers,
including zero and arbitrarily small multipliers. -/
theorem renAffineCollision_uniform (w x : ι→ℝ) (hw : ∀i,0≤w i)
    (ht : ∑i,w i=1) {h : ℝ} (hh : 0<h) (y : ℝ) :
    renCollisionMass (renPairWeight w) (renPairAffine x y) h 0≤5*renCollisionMass w x h 0 := by
  have H (i j k l : ι) :
      (if |renPairAffine x y (i,j)-renPairAffine x y (k,l)-0|≤h
        then renPairWeight w (i,j)*renPairWeight w (k,l) else 0) =
      w j*w l * (if |x i-x k-(-y*(x j-x l))|≤h then w i*w k else 0) := by
    unfold renPairAffine renPairWeight
    rw [show x i+y*x j-(x k+y*x l)-0=x i-x k-(-y*(x j-x l)) by ring]
    split <;> ring
  unfold renCollisionMass
  simp_rw [Fintype.sum_prod_type]
  simp_rw [H]
  -- Rearrange four finite sums, preserving original indices.
  let F := fun i j k l : ι => w j*w l *
      (if |x i-x k-(-y*(x j-x l))|≤h then w i*w k else 0)
  have E : (∑ i,∑j,∑k,∑l,F i j k l) =
      ∑j,∑l,w j*w l * renCollisionMass w x h (-y*(x j-x l)) := by
    calc
      _ = ∑j,∑i,∑k,∑l,F i j k l := Finset.sum_comm
      _ = ∑j,∑i,∑l,∑k,F i j k l := by
        apply Finset.sum_congr rfl
        intro j _
        apply Finset.sum_congr rfl
        intro i _
        exact Finset.sum_comm
      _ = ∑j,∑l,∑i,∑k,F i j k l := by
        apply Finset.sum_congr rfl
        intro j _
        exact Finset.sum_comm
      _ = _ := by simp [F,renCollisionMass,Finset.mul_sum]
  change (∑ i,∑j,∑k,∑l,F i j k l) ≤ _
  rw [E]
  calc
    _ ≤ ∑j,∑l,w j*w l*(5*renCollisionMass w x h 0) := by
      apply Finset.sum_le_sum
      intro j _
      apply Finset.sum_le_sum
      intro l _
      have H' := renCollisionMass_shift_bound w x hw hh (C:=1) (by norm_num) (-y*(x j-x l))
      have hc : ((2*⌈(1:ℝ)⌉+3).toNat:ℝ)=5 := by norm_num [Int.toNat]
      rw [one_mul,hc] at H'
      exact mul_le_mul_of_nonneg_left H' (mul_nonneg (hw j) (hw l))
    _ = _ := by simp_rw [mul_assoc,←Finset.mul_sum,←Finset.sum_mul,ht,one_mul]; rfl

/-- The near-zero range has mass bounded by the original weighted
Frostman window, so discarding it does not need a separate smooth law. -/
theorem renMixedCollision_discard (w x : ι→ℝ) (hw : ∀i,0≤w i)
    (ht : ∑i,w i=1) {h b C : ℝ} (hh : 0<h)
    (hball : renFiniteBallMass w x b 0 ≤ C) :
    (∑ i,if |x i|≤b then w i*renCollisionMass (renPairWeight w) (renPairAffine x (x i)) h 0 else 0) ≤
      5*C*renCollisionMass w x h 0 := by
  calc
    _ ≤ ∑i,(if |x i|≤b then w i else 0)*(5*renCollisionMass w x h 0) := by
      apply Finset.sum_le_sum
      intro i _
      by_cases Hi : |x i|≤b
      · simp only [if_pos Hi]
        exact mul_le_mul_of_nonneg_left (renAffineCollision_uniform w x hw ht hh (x i)) (hw i)
      · simp [Hi]
    _ = renFiniteBallMass w x b 0*(5*renCollisionMass w x h 0) := by
      simp only [renFiniteBallMass,sub_zero,Finset.sum_mul]
    _ ≤ _ := (mul_le_mul_of_nonneg_right hball (mul_nonneg (by norm_num)
      (renCollisionMass_nonneg w x hw _ _))).trans_eq (by ring)

end
end Falconer
