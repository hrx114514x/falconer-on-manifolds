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
theorem actualLiteralOccupiedFloorCodes_labels_class
    (basis : OrthonormalBasis (Fin d) ℝ E) (o : E) (C : FrostmanCube d)
    (leaves : Finset (FrostmanCube.GridLeaf d N)) (a b : ℕ) (hb:b≤N)
    (P : List (Fin d→Bool)) (K : Set E) :
    let s := actualLiteralOccupiedFloorCodes leaves a b P
    let o' := suffixCanonicalFloorOrigin basis o C
    let h := C.side/(2:ℝ)^b
    let X := SuffixParent basis o C P∩K
    ∃ path : (Fin d→ℤ)→List (Fin d→Bool), ∀ j∈s, (path j).length=b ∧ (path j).take a=P ∧
      nearShellCell basis o' h X j=SuffixParent basis o C (path j)∩K := by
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
  refine ⟨hlen,hpre,?_⟩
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

theorem actualLiteralOccupiedFloorCodes_class_union
    (basis : OrthonormalBasis (Fin d) ℝ E) (o : E) (C : FrostmanCube d)
    (leaves : Finset (FrostmanCube.GridLeaf d N)) (a b : ℕ) (hab:a≤b) (hb:b≤N)
    (P : List (Fin d→Bool)) (hP:P.length=a) :
    let K := literalCanonicalClassSupport basis o C leaves
    let X := SuffixParent basis o C P∩K
    let s := actualLiteralOccupiedFloorCodes leaves a b P
    X=⋃ z∈s,nearShellCell basis (suffixCanonicalFloorOrigin basis o C) (C.side/(2:ℝ)^b) X z := by
  dsimp only
  ext x
  constructor
  · intro hx
    exact mem_iUnion₂.mpr ⟨_,actualLiteralOccupiedFloorCodes_cover basis o C leaves a b hab hb P hP x hx.1 hx.2,⟨hx,rfl⟩⟩
  · intro hx
    obtain ⟨z,hz,hx⟩ := mem_iUnion₂.mp hx
    exact hx.1

theorem actualLiteralOccupiedFloorCodes_nonempty
    (ctx : ActualLiteralNamedContext E d N) (leaves : Finset (FrostmanCube.GridLeaf d N))
    (a b : ℕ) (hab:a≤b) (hb:b≤N) (P : List (Fin d→Bool)) (hP:P.length=a)
    (hclass:∀ᵐ x ∂ctx.measure,x∈literalCanonicalClassSupport ctx.basis ctx.origin ctx.cube leaves)
    (hM : ctx.measure (SuffixParent ctx.basis ctx.origin ctx.cube P)≠0) :
    (actualLiteralOccupiedFloorCodes leaves a b P).Nonempty :=
  (literalCanonical_parent_nonempty ctx.measure ctx.basis ctx.origin ctx.cube leaves a b hab hb P hP hclass hM).image _

end
end Falconer
