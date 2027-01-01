import Falconer.RenScalarCellCompression
import Falconer.RenScalarApproxAddEnergy

namespace Falconer
noncomputable section
open Finset Set
open scoped BigOperators
open Classical
set_option maxHeartbeats 2000000
variable {ι κ : Type*} [Fintype ι] [Fintype κ]

theorem renScalarCells_square_upper (w x : ι→ℝ) (hw : ∀i,0≤w i)
    {h : ℝ} (hh : 0<h) :
    renCollisionMass w x h 0 ≤ 11*∑k∈renScalarCells x h,(renScalarCellWeight w x h k)^2 := by
  let P := renScalarCells x h
  let Z := renScalarCellIndex x h
  let W := fun k : ↥P => renScalarCellWeight w x h k
  let a := fun k : ↥P => ((k:ℤ):ℝ)
  have hW : ∀k,0≤W k := fun k=>renScalarCells_weight_nonneg w x h hw k
  have H : renCollisionMass w x h 0 ≤ renCollisionMass w (a∘Z) 2 0 := by
    unfold renCollisionMass
    apply Finset.sum_le_sum
    intro i _
    apply Finset.sum_le_sum
    intro j _
    by_cases Hij : |x i-x j-0|≤h
    · have Hd := renScalarRound_difference hh (x i) (x j)
      have Ht : |renScalarRounded h (x i)-renScalarRounded h (x j)|≤2*h := by
        have H' := abs_sub_le (x i-x j) (0:ℝ) ((x i-x j)-(renScalarRounded h (x i)-renScalarRounded h (x j)))
        simp only [sub_zero,zero_sub,abs_neg] at H'
        rw [show x i-x j-(x i-x j-(renScalarRounded h (x i)-renScalarRounded h (x j)))=
          renScalarRounded h (x i)-renScalarRounded h (x j) by ring] at H'
        linarith [show |x i-x j|≤h by simpa using Hij]
      have Hq : |(a∘Z) i-(a∘Z) j-0|≤2 := by
        change |((renScalarFloor h (x i):ℤ):ℝ)-((renScalarFloor h (x j):ℤ):ℝ)-0|≤2
        unfold renScalarRounded at Ht
        rw [←mul_sub,abs_mul,abs_of_pos hh] at Ht
        simp only [sub_zero]
        exact le_of_mul_le_mul_left (Ht.trans_eq (mul_comm _ _)) hh
      rw [if_pos Hij,if_pos Hq]
    · rw [if_neg Hij]
      split
      · exact mul_nonneg (hw i) (hw j)
      · exact le_rfl
  have H' := renFiniteLawLabel_collision w Z (renScalarCellIndex_surj x h) a 2 0
  rw [renScalarCellIndex_weight] at H'
  apply H.trans
  rw [H']
  have Hshift := renCollisionMass_shift_bound W a hW (h:=1/2) (by norm_num) (C:=4) (by norm_num) 0
  norm_num [Int.toNat] at Hshift
  apply Hshift.trans
  have He : renCollisionMass W a (1/2) 0=∑k,W k^2 := by
    unfold renCollisionMass
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_eq_single i]
    · simp [pow_two]
    · intro j _ hne
      have Hne : ¬ |a i-a j-0|≤1/2 := by
        change ¬ |((i:ℤ):ℝ)-((j:ℤ):ℝ)-0|≤1/2
        rw [renInt_half_collision_iff]
        intro he
        exact hne (Subtype.ext he.symm)
      rw [if_neg Hne]
    · simp
  rw [He]
  change 11*(∑k∈P.attach,(renScalarCellWeight w x h (k:ℤ))^2) ≤ _
  change 11*(∑k∈P.attach,(fun k : ℤ=>(renScalarCellWeight w x h k)^2) k) ≤ 11*(∑k∈P,(fun k : ℤ=>(renScalarCellWeight w x h k)^2) k)
  apply le_of_eq
  congr 1
  exact Finset.sum_attach P (fun k : ℤ=>(renScalarCellWeight w x h k)^2)

theorem renScalarCellWeight_sum (w : κ→ι→ℝ) (x : ι→ℝ) (h : ℝ) (k : ℤ) :
    renScalarCellWeight (fun i=>∑j,w j i) x h k =
      ∑j,renScalarCellWeight (w j) x h k := by
  unfold renScalarCellWeight renFiniteLawLabelWeight
  exact Finset.sum_comm

/-- Diagonal energy bound for an arbitrary finite decomposition of
the same original weights. This is the discrete analogue of Li's
Cauchy-Schwarz step in dyadic density selection. No probability
normalization and no deep expansion are needed. -/
theorem renCollisionMass_decompose (w : κ→ι→ℝ) (x : ι→ℝ)
    (hw : ∀j i,0≤w j i) {h : ℝ} (hh : 0<h) :
    renCollisionMass (fun i=>∑j,w j i) x h 0 ≤
      11*(Fintype.card κ:ℝ)*(∑j,renCollisionMass (w j) x h 0) := by
  have H := renScalarCells_square_upper (fun i=>∑j,w j i) x
    (fun i=>Finset.sum_nonneg fun j _=>hw j i) hh
  apply H.trans
  simp_rw [renScalarCellWeight_sum]
  calc
    _ ≤ 11*(∑k∈renScalarCells x h,(Fintype.card κ:ℝ)*∑j,(renScalarCellWeight (w j) x h k)^2) := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      apply Finset.sum_le_sum
      intro k _
      simpa [Finset.sum_const,nsmul_eq_mul] using
        (Finset.sum_mul_sq_le_sq_mul_sq (R:=ℝ) Finset.univ (fun _ : κ=>1) (fun j=>renScalarCellWeight (w j) x h k))
    _ = 11*(Fintype.card κ:ℝ)*(∑j,∑k∈renScalarCells x h,(renScalarCellWeight (w j) x h k)^2) := by
      rw [←Finset.mul_sum,Finset.sum_comm]
      ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact Finset.sum_le_sum fun j _=>renScalarCells_square_bound (w j) x (hw j) hh

def renMassPart (w : ι→ℝ) (label : ι→κ) (j : κ) :=
  fun i=>if label i=j then w i else 0

theorem renMassPart_total (w : ι→ℝ) (label : ι→κ) (i : ι) :
    ∑j,renMassPart w label j i=w i := by
  simp [renMassPart]

def renPairMassPart (w : ι→ℝ) (label : ι→κ) (p : κ×κ) :=
  fun q : ι×ι=>renMassPart w label p.1 q.1*renMassPart w label p.2 q.2

theorem renPairMassPart_total (w : ι→ℝ) (label : ι→κ) (q : ι×ι) :
    ∑p,renPairMassPart w label p q=renPairWeight w q := by
  unfold renPairMassPart renPairWeight
  rw [Fintype.sum_prod_type]
  simp only [Prod.fst,Prod.snd]
  rw [←Finset.sum_mul_sum,renMassPart_total,renMassPart_total]

theorem renAffineCollision_decompose (w x : ι→ℝ) (hw : ∀i,0≤w i)
    (label : ι→κ) {h : ℝ} (hh : 0<h) (y : ℝ) :
    renCollisionMass (renPairWeight w) (renPairAffine x y) h 0 ≤
      11*(Fintype.card κ:ℝ)^2 *
        ∑p,renCollisionMass (renPairMassPart w label p) (renPairAffine x y) h 0 := by
  have hnon (p : κ×κ) (q : ι×ι) : 0≤renPairMassPart w label p q := by
    unfold renPairMassPart renMassPart
    apply mul_nonneg
    · split
      · exact hw _
      · exact le_rfl
    · split
      · exact hw _
      · exact le_rfl
  have H := renCollisionMass_decompose (renPairMassPart w label) (renPairAffine x y) hnon hh
  simp_rw [renPairMassPart_total] at H
  rw [Fintype.card_prod,Nat.cast_mul,←pow_two] at H
  exact H

end
end Falconer
