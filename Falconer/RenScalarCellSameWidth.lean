import Falconer.RenScalarCellCompression
import Falconer.RenScalarCollisionDecompose
import Falconer.RenScalarClassNormalize

namespace Falconer
noncomputable section
open Finset Set
open scoped BigOperators
open Classical
set_option maxHeartbeats 2000000
variable {ι : Type*} [Fintype ι]

/-- True compressed occupied-cell law has original self-collision
comparable at the very same mesh. Both directions are explicit. -/
theorem renScalarCellCompression_self_compare (w x : ι→ℝ) (hw : ∀i,0≤w i)
    {h : ℝ} (hh : 0<h) :
    let P := renScalarCells x h
    let W := fun k : ↥P=>renScalarCellWeight w x h k
    let a := fun k : ↥P=>h*((k:ℤ):ℝ)
    renCollisionMass w x h 0≤11*renCollisionMass W a h 0 ∧
      renCollisionMass W a h 0≤7*renCollisionMass w x h 0 := by
  dsimp only
  let P := renScalarCells x h
  let W := fun k : ↥P=>renScalarCellWeight w x h k
  let a := fun k : ↥P=>h*((k:ℤ):ℝ)
  have hW : ∀k,0≤W k := fun k=>renScalarCells_weight_nonneg w x h hw k
  constructor
  · have H := renScalarCells_square_upper w x hw hh
    apply H.trans
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    have Hdiag := renCollisionMass_diagonal W a hW hh.le
    change (∑ k∈P,(renScalarCellWeight w x h k)^2)≤renCollisionMass W a h 0
    have Hattach := Finset.sum_attach P (fun k=>(renScalarCellWeight w x h k)^2)
    rw [←Hattach]
    exact Hdiag
  · have H := renFiniteLawLabel_collision w (renScalarCellIndex x h)
      (renScalarCellIndex_surj x h) a h 0
    rw [renScalarCellIndex_weight] at H
    change renCollisionMass W a h 0≤_
    rw [←H]
    have H' : renCollisionMass w (a∘renScalarCellIndex x h) h 0≤renCollisionMass w x (2*h) 0 := by
      unfold renCollisionMass
      apply Finset.sum_le_sum
      intro i _
      apply Finset.sum_le_sum
      intro j _
      by_cases hij : |(a∘renScalarCellIndex x h) i-(a∘renScalarCellIndex x h) j-0|≤h
      · have Hd := renScalarRound_difference hh (x i) (x j)
        have Hr : |renScalarRounded h (x i)-renScalarRounded h (x j)|≤h := by
          simpa [a,renScalarCellIndex,renScalarRounded,Function.comp_apply] using hij
        have Ht := abs_sub_le (x i-x j) (renScalarRounded h (x i)-renScalarRounded h (x j)) (0:ℝ)
        simp only [sub_zero] at Ht
        have H' : |x i-x j-0|≤2*h := by rw [sub_zero,two_mul]; exact Ht.trans (add_le_add Hd Hr)
        rw [if_pos hij,if_pos H']
      · rw [if_neg hij]
        split
        · exact mul_nonneg (hw i) (hw j)
        · exact le_rfl
    apply H'.trans
    have Hs := renCollisionMass_shift_bound w x hw hh (C:=2) (by norm_num) 0
    norm_num [Int.toNat] at Hs
    exact Hs

/-- Original affine collision transfers to the *same* mesh compressed
law, paying only one elementary width factor. This allows the
separated-law flattening argument to be used on genuine general
finite laws. -/
theorem renScalarCellCompression_samewidth (w x : ι→ℝ) (hw : ∀i,0≤w i)
    {h B : ℝ} (hh : 0<h) (hB : 0≤B) (y : ℝ) (hy : |y|≤B) :
    let P := renScalarCells x h
    let W := fun k : ↥P=>renScalarCellWeight w x h k
    let a := fun k : ↥P=>h*((k:ℤ):ℝ)
    renCollisionMass (renPairWeight w) (renPairAffine x y) h 0≤
      ((2*⌈2+B⌉+3).toNat:ℝ)*
        renCollisionMass (renPairWeight W) (renPairAffine a y) h 0 := by
  dsimp only
  let P := renScalarCells x h
  let W := fun k : ↥P=>renScalarCellWeight w x h k
  let a := fun k : ↥P=>h*((k:ℤ):ℝ)
  have hW : ∀k,0≤W k := fun k=>renScalarCells_weight_nonneg w x h hw k
  have H := renScalarCellCompression_collision w x hw hh y
  apply H.trans
  have Hr : (2+|y|)*h≤(2+B)*h := mul_le_mul_of_nonneg_right (by linarith) hh.le
  apply (renCollisionMass_mono (renPairWeight W) (renPairAffine a y) (renPairWeight_nonneg W hW) Hr 0).trans
  exact renCollisionMass_shift_bound (renPairWeight W) (renPairAffine a y) (renPairWeight_nonneg W hW)
    hh (C:=2+B) (by linarith) 0

theorem renScalarCellCompression_separated (x : ι→ℝ) {h : ℝ} (hh : 0<h) :
    ∀ i j : ↥(renScalarCells x h), i≠j→h≤|h*((i:ℤ):ℝ)-h*((j:ℤ):ℝ)| := by
  intro i j hij
  rw [←mul_sub,abs_mul,abs_of_pos hh]
  apply le_trans (show h≤h*1 by simp)
  apply mul_le_mul_of_nonneg_left _ hh.le
  have H : (i:ℤ)≠(j:ℤ) := fun he=>hij (Subtype.ext he)
  have H' : 1≤|(i:ℤ)-(j:ℤ)| := by
    rcases le_total 0 ((i:ℤ)-(j:ℤ)) with Hp|Hn
    · rw [abs_of_nonneg Hp]; omega
    · rw [abs_of_nonpos Hn]; omega
  exact_mod_cast H'

theorem renScalarCellCompression_ball (w x : ι→ℝ) (hw : ∀i,0≤w i)
    {h r : ℝ} (hh : 0<h) (c : ℝ) :
    let P := renScalarCells x h
    let W := fun k : ↥P=>renScalarCellWeight w x h k
    let a := fun k : ↥P=>h*((k:ℤ):ℝ)
    renFiniteBallMass W a r c≤renFiniteBallMass w x (r+h) c := by
  dsimp only
  let P := renScalarCells x h
  unfold renFiniteBallMass
  change (∑k∈P.attach,if |h*((k:ℤ):ℝ)-c|≤r then renScalarCellWeight w x h k else 0)≤_
  have H := Finset.sum_attach P (fun k : ℤ=>if |h*(k:ℝ)-c|≤r then renScalarCellWeight w x h k else 0)
  rw [H]
  exact renScalarCells_weight_ball w x hw hh c

/-- Original support bound survives true floor-cell compression
with just one mesh enlargement. -/
theorem renScalarCellCompression_support (x : ι→ℝ) {h B : ℝ}
    (hh : 0<h) (hx : ∀i,|x i|≤B) :
    ∀k : ↥(renScalarCells x h), |h*((k:ℤ):ℝ)|≤B+h := by
  intro k
  obtain ⟨i,_,hi⟩ := Finset.mem_image.mp k.property
  have hi' : renScalarFloor h (x i)=(k:ℤ) := hi
  rw [←hi']
  change |renScalarRounded h (x i)|≤B+h
  have H := renScalarRound_error hh (x i)
  have H' : |x i-renScalarRounded h (x i)|≤h := by rw [abs_of_nonneg H.1]; exact H.2.le
  have H'' := abs_sub_le (renScalarRounded h (x i)) (x i) 0
  simp only [sub_zero,abs_sub_comm] at H''
  linarith [hx i]

/-- Original averaged affine collision transfers to a separated
occupied-cell probability law at the same scale, preserving relative
high collision up to the explicit width constant. -/
theorem renScalarCellCompression_mixed_relative {ω : Type*} [Fintype ω]
    (w x : ι→ℝ) (u y : ω→ℝ) (hw : ∀i,0≤w i) (hu : ∀j,0≤u j)
    {h B η : ℝ} (hh : 0<h) (hB : 0≤B) (hη : 0≤η) (hy : ∀j,|y j|≤B)
    (H : η*renCollisionMass w x h 0≤
      ∑j,u j*renCollisionMass (renPairWeight w) (renPairAffine x (y j)) h 0) :
    let P := renScalarCells x h
    let W := fun k : ↥P=>renScalarCellWeight w x h k
    let a := fun k : ↥P=>h*((k:ℤ):ℝ)
    η/(7*((2*⌈2+B⌉+3).toNat:ℝ))*renCollisionMass W a h 0≤
      ∑j,u j*renCollisionMass (renPairWeight W) (renPairAffine a (y j)) h 0 := by
  dsimp only
  let P := renScalarCells x h
  let W := fun k : ↥P=>renScalarCellWeight w x h k
  let a := fun k : ↥P=>h*((k:ℤ):ℝ)
  let D : ℝ := ((2*⌈2+B⌉+3).toNat:ℝ)
  have hD : 0<D := by
    dsimp [D]
    have H' := Int.ceil_nonneg (show 0≤2+B by linarith)
    exact_mod_cast (show 0<(2*⌈2+B⌉+3).toNat by omega)
  have Hself := (renScalarCellCompression_self_compare w x hw hh).2
  have Hmixed : η*renCollisionMass w x h 0≤D*(∑j,u j*renCollisionMass (renPairWeight W)
      (renPairAffine a (y j)) h 0) := by
    apply H.trans
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j _
    have H' := renScalarCellCompression_samewidth w x hw hh hB (y j) (hy j)
    exact (mul_le_mul_of_nonneg_left H' (hu j)).trans_eq (by ring)
  change η/(7*D)*renCollisionMass W a h 0≤_
  rw [div_mul_eq_mul_div]
  apply (div_le_iff₀ (by positivity : 0<7*D)).mpr
  have H' := mul_le_mul_of_nonneg_left Hself hη
  have H'' := mul_le_mul_of_nonneg_left Hmixed (by norm_num : (0:ℝ)≤7)
  nlinarith

end
end Falconer
