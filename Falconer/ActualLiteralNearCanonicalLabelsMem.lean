import Falconer.ActualLiteralFarOccupationAE
import Falconer.ActualLiteralDirectConversion
open Set MeasureTheory Metric Filter
open scoped ENNReal
namespace Falconer
noncomputable section
open Classical
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {d N : ℕ}

/-- An actual occupied code always carries its original descendant
path directly from the occupied finite list. This does not require
any assertion about cells outside the class. -/
theorem actualLiteralOccupiedFloorCodes_labels_class_mem
    (basis : OrthonormalBasis (Fin d) ℝ E) (o : E) (C : FrostmanCube d)
    (leaves : Finset (FrostmanCube.GridLeaf d N)) (a b : ℕ) (hb:b≤N)
    (P : List (Fin d→Bool)) (K : Set E) :
    let s := actualLiteralOccupiedFloorCodes leaves a b P
    let o' := suffixCanonicalFloorOrigin basis o C
    let h := C.side/(2:ℝ)^b
    let X := SuffixParent basis o C P∩K
    ∃ path : (Fin d→ℤ)→List (Fin d→Bool), ∀ j∈s, (path j).length=b ∧ (path j).take a=P ∧
      nearShellCell basis o' h X j=SuffixParent basis o C (path j)∩K ∧
      path j∈bCanonicalParentPrefixes leaves a b P := by
  dsimp only
  let s := actualLiteralOccupiedFloorCodes leaves a b P
  have hmem (j : Fin d→ℤ) (hj:j∈s) : ∃ p∈bCanonicalParentPrefixes leaves a b P,FrostmanCube.code p=j :=
    Finset.mem_image.mp hj
  let path := fun j=>if hj:j∈s then Classical.choose (hmem j hj) else []
  refine ⟨path,?_⟩
  intro j hj
  let l : bCanonicalParentPrefixes leaves a b P :=
    ⟨Classical.choose (hmem j hj),(Classical.choose_spec (hmem j hj)).1⟩
  have heq : path j=l.val := by
    have hj' : j∈s := hj
    simp only [path,dif_pos hj',l]
  have hcode : FrostmanCube.code l.val=j := (Classical.choose_spec (hmem j hj)).2
  have hlen := bCanonicalParent_length leaves a b hb P l
  have hpre := bCanonicalParent_take leaves a b P l
  rw [heq]
  refine ⟨hlen,hpre,?_,l.property⟩
  ext x
  change ((x∈SuffixParent basis o C P ∧ x∈K) ∧
    nearShellAddress basis (suffixCanonicalFloorOrigin basis o C) (C.side/(2:ℝ)^b) x=j) ↔
      x∈SuffixParent basis o C l.val ∧ x∈K
  rw [←hcode,suffixCanonicalFloor_address_iff basis o C l.val b hlen x]
  constructor
  · rintro ⟨⟨_,hK⟩,hl⟩
    exact ⟨hl,hK⟩
  · rintro ⟨hl,hK⟩
    have hp : x∈SuffixParent basis o C P := by
      rw [←hpre]
      exact C.descend_take_subset l.val a hl
    exact ⟨⟨hp,hK⟩,hl⟩

end
end Falconer
