import Falconer.ActualBCanonicalAnchor
import Falconer.RegularActualCells

open Set MeasureTheory Metric
open scoped BigOperators
namespace Falconer
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]
  {d N : ℕ}

/-- All original occupied depth-p labels of the fixed class. -/
def bCanonicalOccupiedPrefixes (leaves : Finset (FrostmanCube.GridLeaf d N)) (p : ℕ) :
    Finset (List (Fin d→Bool)) :=
  leaves.image (fun l => l.val.take p)

/-- The actual occupied descendant labels of a depth-a parent are
exactly the corresponding original full-prefix filter. -/
def bCanonicalParentPrefixes (leaves : Finset (FrostmanCube.GridLeaf d N))
    (a p : ℕ) (parent : List (Fin d→Bool)) : Finset (List (Fin d→Bool)) :=
  (bCanonicalOccupiedPrefixes leaves p).filter (fun l => l.take a=parent)

def bCanonicalParentEmbedding (leaves : Finset (FrostmanCube.GridLeaf d N))
    (a p : ℕ) (parent : List (Fin d→Bool)) :
    (bCanonicalParentPrefixes leaves a p parent)↪(bCanonicalOccupiedPrefixes leaves p) :=
  ⟨fun l => ⟨l.val,(Finset.mem_filter.mp l.property).1⟩,fun x y h=>Subtype.ext (congrArg (fun z : bCanonicalOccupiedPrefixes leaves p => z.val) h)⟩

theorem bCanonicalOccupied_length (leaves : Finset (FrostmanCube.GridLeaf d N)) (p : ℕ) (hp : p≤N)
    (l : bCanonicalOccupiedPrefixes leaves p) : l.val.length=p := by
  obtain ⟨z,hz,he⟩ := Finset.mem_image.mp l.property
  rw [←he,List.length_take,z.property,min_eq_left hp]

theorem bCanonicalParent_length (leaves : Finset (FrostmanCube.GridLeaf d N)) (a p : ℕ) (hp : p≤N)
    (parent : List (Fin d→Bool)) (l : bCanonicalParentPrefixes leaves a p parent) :
    l.val.length=p := bCanonicalOccupied_length leaves p hp (bCanonicalParentEmbedding leaves a p parent l)

theorem bCanonicalParent_take (leaves : Finset (FrostmanCube.GridLeaf d N)) (a p : ℕ)
    (parent : List (Fin d→Bool)) (l : bCanonicalParentPrefixes leaves a p parent) :
    l.val.take a=parent := (Finset.mem_filter.mp l.property).2

/-- Every original class point in the parent has one of these true
occupied child labels, without dropping boundaries. -/
theorem bCanonicalParent_covers_original
    (b : OrthonormalBasis (Fin d) ℝ E) (o : E) (C : FrostmanCube d)
    (leaves : Finset (FrostmanCube.GridLeaf d N)) (a p : ℕ) (hap : a≤p) (hp : p≤N)
    (parent : List (Fin d→Bool)) (hpar : parent.length=a)
    {x:E} (hxClass : nearShellCoordinates b o x∈C.gridLeafUnion leaves)
    (hxParent : x∈suffixPhysicalCube b o (C.descend parent)) :
    ∃ i : bCanonicalParentPrefixes leaves a p parent,
      x∈suffixPhysicalCube b o (C.descend i.val) := by
  obtain ⟨l,hl,hx⟩ := mem_iUnion₂.mp hxClass
  have hpa : l.val.take a=parent := C.descend_eq_of_mem _ _
    (by rw [List.length_take,l.property,min_eq_left (hap.trans hp),hpar])
    (C.descend_take_subset l.val a hx) hxParent
  have hmem : l.val.take p∈bCanonicalParentPrefixes leaves a p parent := by
    apply Finset.mem_filter.mpr
    exact ⟨Finset.mem_image.mpr ⟨l,hl,rfl⟩,by rw [List.take_take,min_eq_left hap,hpa]⟩
  exact ⟨⟨l.val.take p,hmem⟩,C.descend_take_subset l.val p hx⟩

/-- Exact canonical anchor lookup at a known original child point.
In particular descriptor [g,p] uses that child's depth-p full
original test, not its projected or smoothed location. -/
theorem bCanonicalAmbientAnchor_at_child
    (b : OrthonormalBasis (Fin d) ℝ E) (o : E) (C : FrostmanCube d)
    (N p : ℕ) (hp : p≤N) (path : List (Fin d→Bool)) (hlen : path.length=p)
    (D : MaskDescriptor) (hD : D.1≤p) {x : E}
    (hx : x∈suffixPhysicalCube b o (C.descend path)) :
    (bCanonicalAmbientAnchor b o C N D x).val=path.take D.1 := by
  let l := bCanonicalAmbientLeaf b o C N x
  have hl : x∈suffixPhysicalCube b o (C.descend l.val) :=
    bCanonicalAmbientLeaf_mem b o C N x (C.descend_subset path hx)
  have he : l.val.take p=path := C.descend_eq_of_mem _ _
    (by simp [l.property,hp,hlen,min_eq_left hp])
    (suffixPhysicalCube_prefix b o C l p hl) hx
  change (bCanonicalAnchor D.1 l).val=_
  rw [bCanonicalAnchor_val,←he,List.take_take,min_eq_left hD]

end
end Falconer
