import Falconer.RenScalarRoundLaw

namespace Falconer
noncomputable section
open Finset Set
open scoped BigOperators
open Classical
set_option maxHeartbeats 2000000
variable {ι α : Type*} [Fintype ι] [DecidableEq α]

theorem renFiniteLawLabel_pair_prod (w : ι→ℝ) (z : ι→α) (a b : α) :
    renFiniteLawLabelWeight (renPairWeight w) (fun p : ι×ι=>(z p.1,z p.2)) (a,b)=
      renFiniteLawLabelWeight w z a*renFiniteLawLabelWeight w z b := by
  unfold renFiniteLawLabelWeight
  simp only [Finset.sum_filter]
  rw [Fintype.sum_prod_type,Finset.sum_mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  by_cases hi : z i=a <;> by_cases hj : z j=b <;> simp [renPairWeight,hi,hj]

theorem renFiniteLawLabel_pair_image (z : ι→α) :
    Finset.univ.image (fun p : ι×ι=>(z p.1,z p.2)) =
      (Finset.univ.image z).product (Finset.univ.image z) := by
  ext p
  constructor
  · intro hp
    obtain ⟨q,_,hq⟩ := mem_image.mp hp
    exact mem_product.mpr ⟨mem_image.mpr ⟨q.1,Finset.mem_univ _,congrArg Prod.fst hq⟩,
      mem_image.mpr ⟨q.2,Finset.mem_univ _,congrArg Prod.snd hq⟩⟩
  · intro hp
    obtain ⟨hp1,hp2⟩ := mem_product.mp hp
    obtain ⟨i,_,hi⟩ := mem_image.mp hp1
    obtain ⟨j,_,hj⟩ := mem_image.mp hp2
    exact mem_image.mpr ⟨(i,j),Finset.mem_univ _,Prod.ext hi hj⟩

def renScalarCellWeight (w x : ι→ℝ) (h : ℝ) (k : ℤ) :=
  renFiniteLawLabelWeight w (renScalarFloor h ∘ x) k

def renScalarCells (x : ι→ℝ) (h : ℝ) :=
  Finset.univ.image (renScalarFloor h ∘ x)

theorem renScalarCells_weight_nonneg (w x : ι→ℝ) (h : ℝ) (hw : ∀i,0≤w i) :
    ∀k,0≤renScalarCellWeight w x h k :=
  renFiniteLawLabel_nonneg w _ hw

theorem renScalarCells_weight_total (w x : ι→ℝ) (h : ℝ) (ht : ∑i,w i=1) :
    ∑k∈renScalarCells x h,renScalarCellWeight w x h k=1 :=
  renFiniteLawLabel_total w _ ht

theorem renScalarCells_weight_ball (w x : ι→ℝ) (hw : ∀i,0≤w i)
    {h r : ℝ} (hh : 0<h) (c : ℝ) :
    (∑k∈renScalarCells x h, if |h*(k:ℝ)-c|≤r then renScalarCellWeight w x h k else 0) ≤
      renFiniteBallMass w x (r+h) c := by
  have H := renFiniteLawLabel_sum w (renScalarFloor h ∘ x)
    (fun k=>if |h*(k:ℝ)-c|≤r then (1:ℝ) else 0)
  unfold renScalarCells renScalarCellWeight
  have H' : ∑k∈Finset.univ.image (renScalarFloor h ∘ x), (if |h*(k:ℝ)-c|≤r then renFiniteLawLabelWeight w (renScalarFloor h ∘ x) k else 0) =
      ∑i,if |renScalarRounded h (x i)-c|≤r then w i else 0 := by
    calc
      _ = ∑k∈Finset.univ.image (renScalarFloor h ∘ x),renFiniteLawLabelWeight w (renScalarFloor h ∘ x) k*(if |h*(k:ℝ)-c|≤r then 1 else 0) := by
        apply Finset.sum_congr rfl
        intro k _
        split <;> simp_all
      _ = _ := by
        rw [←H]
        apply Finset.sum_congr rfl
        intro i _
        dsimp [renScalarRounded,Function.comp_def]
        split <;> simp_all
  -- Directly regroup weighted indicators; both sides of H are finite original indices.
  rw [H']
  unfold renFiniteBallMass
  apply Finset.sum_le_sum
  intro i _
  by_cases Hi : |renScalarRounded h (x i)-c|≤r
  · have Hx : |x i-renScalarRounded h (x i)|≤h := by
      have H0 := renScalarRound_error hh (x i)
      rw [abs_of_nonneg H0.1]
      exact H0.2.le
    have H' : |x i-c|≤r+h := by
      have := abs_sub_le (x i) (renScalarRounded h (x i)) c
      linarith
    simp [Hi,H']
  · rw [if_neg Hi]
    split
    · exact hw i
    · exact le_rfl

/-- The squared cell masses are controlled by actual original mesh
collision, independent of repeated labels. -/
theorem renScalarCells_square_bound (w x : ι→ℝ) (hw : ∀i,0≤w i)
    {h : ℝ} (hh : 0<h) :
    ∑k∈renScalarCells x h,(renScalarCellWeight w x h k)^2 ≤ renCollisionMass w x h 0 := by
  let z := renScalarFloor h ∘ x
  let W := renFiniteLawLabelWeight w z
  have H := renFiniteLawLabel_pair_sum w z (fun a b=>if a=b then (1:ℝ) else 0)
  have H' : (∑a∈Finset.univ.image z,∑b∈Finset.univ.image z,W a*W b*(if a=b then 1 else 0)) =
      ∑a∈Finset.univ.image z,(W a)^2 := by
    apply Finset.sum_congr rfl
    intro a ha
    rw [Finset.sum_eq_single a]
    · simp [pow_two]
    · intro b hb hne
      simp [Ne.symm hne]
    · intro hnot
      exact (hnot ha).elim
  rw [H'] at H
  change (∑k∈Finset.univ.image z,(W k)^2) ≤ _
  rw [←H]
  unfold renCollisionMass
  apply Finset.sum_le_sum
  intro i _
  apply Finset.sum_le_sum
  intro j _
  by_cases he : z i=z j
  · have hd : |x i-x j-0|≤h := by
      apply le_of_lt
      simpa using (TranslatedBinCollision.same_bin_distance hh
        (k:=z i) (show x i∈TranslatedBinCollision.bin h (z i) from rfl)
        (show x j∈TranslatedBinCollision.bin h (z i) from he.symm))
    simp only [sub_zero,if_pos he,if_pos (by simpa using hd : |x i-x j|≤h),mul_one,le_rfl]
  · simp [he]
    split
    · exact mul_nonneg (hw i) (hw j)
    · exact le_rfl

end
end Falconer
