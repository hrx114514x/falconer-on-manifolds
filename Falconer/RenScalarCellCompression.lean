import Falconer.RenScalarCellLaw

namespace Falconer
noncomputable section
open Finset Set
open scoped BigOperators
open Classical
set_option maxHeartbeats 2000000
variable {ι α : Type*} [Fintype ι] [Fintype α] [DecidableEq α]

theorem renFiniteLawLabel_univ (z : ι→α) (hz : Function.Surjective z) :
    Finset.univ.image z=Finset.univ := by
  ext a
  constructor
  · intro _
    exact Finset.mem_univ _
  · intro _
    obtain ⟨i,hi⟩:=hz a
    exact mem_image.mpr ⟨i,Finset.mem_univ _,hi⟩

theorem renFiniteLawLabel_collision (w : ι→ℝ) (z : ι→α) (hz : Function.Surjective z)
    (x : α→ℝ) (h a : ℝ) :
    renCollisionMass w (x∘z) h a =
      renCollisionMass (renFiniteLawLabelWeight w z) x h a := by
  have H := renFiniteLawLabel_pair_sum w z (fun i j=>if |x i-x j-a|≤h then (1:ℝ) else 0)
  rw [renFiniteLawLabel_univ z hz] at H
  unfold renCollisionMass
  calc
    _ = ∑i,∑j,w i*w j*(if |x (z i)-x (z j)-a|≤h then 1 else 0) := by
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      simp only [Function.comp_apply]
      split <;> simp_all
    _ = _ := H.trans (by
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      split <;> simp_all)

theorem renFiniteLawLabel_affine_collision (w : ι→ℝ) (z : ι→α) (hz : Function.Surjective z)
    (x : α→ℝ) (h y a : ℝ) :
    renCollisionMass (renPairWeight w) (renPairAffine (x∘z) y) h a =
      renCollisionMass (renPairWeight (renFiniteLawLabelWeight w z))
        (renPairAffine x y) h a := by
  let Z := fun p : ι×ι=>(z p.1,z p.2)
  have hZ : Function.Surjective Z := by
    intro p
    obtain ⟨i,hi⟩:=hz p.1
    obtain ⟨j,hj⟩:=hz p.2
    exact ⟨(i,j),Prod.ext hi hj⟩
  have H := renFiniteLawLabel_collision (renPairWeight w) Z hZ (renPairAffine x y) h a
  change renCollisionMass (renPairWeight w) (renPairAffine (x∘z) y) h a = _ at H
  have he : renFiniteLawLabelWeight (renPairWeight w) Z =
      renPairWeight (renFiniteLawLabelWeight w z) := by
    funext p
    exact renFiniteLawLabel_pair_prod w z p.1 p.2
  rw [he] at H
  exact H

def renScalarCellIndex (x : ι→ℝ) (h : ℝ) (i : ι) : ↥(renScalarCells x h) :=
  ⟨renScalarFloor h (x i),Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩⟩

theorem renScalarCellIndex_surj (x : ι→ℝ) (h : ℝ) :
    Function.Surjective (renScalarCellIndex x h) := by
  intro k
  obtain ⟨i,_,hi⟩ := Finset.mem_image.mp k.property
  exact ⟨i,Subtype.ext hi⟩

theorem renScalarCellIndex_weight (w x : ι→ℝ) (h : ℝ) :
    renFiniteLawLabelWeight w (renScalarCellIndex x h) =
      fun k : ↥(renScalarCells x h)=>renScalarCellWeight w x h (k:ℤ) := by
  funext k
  unfold renFiniteLawLabelWeight renScalarCellWeight
  congr 1
  ext i
  simp only [mem_filter,Finset.mem_univ,true_and,Function.comp_apply]
  exact Subtype.ext_iff

/-- The true weighted law on occupied cell labels, retaining every
original probability weight. Its affine convolution is exactly the
rounded original affine convolution, while raw collision has only a
fixed width enlargement. -/
theorem renScalarCellCompression_collision (w x : ι→ℝ) (hw : ∀i,0≤w i)
    {h : ℝ} (hh : 0<h) (y : ℝ) :
    renCollisionMass (renPairWeight w) (renPairAffine x y) h 0 ≤
      renCollisionMass (renPairWeight (fun k : ↥(renScalarCells x h)=>renScalarCellWeight w x h k))
        (renPairAffine (fun k : ↥(renScalarCells x h)=>h*((k:ℤ):ℝ)) y)
          ((2+|y|)*h) 0 := by
  apply (renScalarRound_mixedCollision w x hw hh y).trans
  apply le_of_eq
  have H := renFiniteLawLabel_affine_collision w (renScalarCellIndex x h)
    (renScalarCellIndex_surj x h) (fun k=>h*((k:ℤ):ℝ)) ((2+|y|)*h) y 0
  rw [renScalarCellIndex_weight] at H
  exact H

theorem renScalarCellCompression_total (w x : ι→ℝ) (h : ℝ) (ht : ∑i,w i=1) :
    ∑ k : ↥(renScalarCells x h),renScalarCellWeight w x h k=1 := by
  change (∑ k∈(renScalarCells x h).attach,renScalarCellWeight w x h (k:ℤ))=1
  rw [Finset.sum_attach]
  exact renScalarCells_weight_total w x h ht

end
end Falconer
