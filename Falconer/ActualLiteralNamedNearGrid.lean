import Falconer.ActualBCanonicalLattice
import Falconer.ActualSuffixParentData

open Set MeasureTheory Metric
open scoped BigOperators
namespace Falconer
noncomputable section
open Classical
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {d : ℕ}

def suffixCanonicalFloorOrigin (b : OrthonormalBasis (Fin d) ℝ E) (o : E)
    (C : FrostmanCube d) : E :=
  o+b.repr.symm ((EuclideanSpace.equiv (Fin d) ℝ).symm C.origin)

theorem suffixCanonicalFloor_coord (b : OrthonormalBasis (Fin d) ℝ E) (o : E)
    (C : FrostmanCube d) (x : E) (j : Fin d) :
    nearShellCoordinates b (suffixCanonicalFloorOrigin b o C) x j=
      nearShellCoordinates b o x j-C.origin j := by
  unfold nearShellCoordinates suffixCanonicalFloorOrigin
  rw [sub_add_eq_sub_sub,map_sub,LinearIsometryEquiv.apply_symm_apply]
  rfl

theorem suffixCanonicalFloor_address_iff (b : OrthonormalBasis (Fin d) ℝ E) (o : E)
    (C : FrostmanCube d) (P : List (Fin d→Bool)) (p : ℕ) (hp : P.length=p) (x : E) :
    nearShellAddress b (suffixCanonicalFloorOrigin b o C) (C.side/(2:ℝ)^p) x =
      FrostmanCube.code P ↔ x∈suffixPhysicalCube b o (C.descend P) := by
  have hh : 0<C.side/(2:ℝ)^p := div_pos C.pos (by positivity)
  rw [nearShellAddress,renBSGAddr_cell hh]
  change (∀ j, (FrostmanCube.code P j:ℝ)*(C.side/(2:ℝ)^p) ≤
      nearShellCoordinates b (suffixCanonicalFloorOrigin b o C) x j ∧
      nearShellCoordinates b (suffixCanonicalFloorOrigin b o C) x j <
      ((FrostmanCube.code P j:ℝ)+1)*(C.side/(2:ℝ)^p)) ↔ _
  change _ ↔ (∀ j,(C.descend P).origin j≤nearShellCoordinates b o x j ∧
    nearShellCoordinates b o x j<(C.descend P).origin j+(C.descend P).side)
  simp only [suffixCanonicalFloor_coord,C.descend_origin,C.descend_side,hp]
  constructor
  · intro H j
    obtain ⟨h₁,h₂⟩ := H j
    constructor <;> nlinarith
  · intro H j
    obtain ⟨h₁,h₂⟩ := H j
    constructor <;> nlinarith

/-- Every occupied translated floor cell inside the actual parent
is exactly a genuine original depth-p descendant, including its
half-open boundary. No null boundary hypothesis is used. -/
theorem suffixCanonicalFloor_occupied (b : OrthonormalBasis (Fin d) ℝ E) (o : E)
    (C : FrostmanCube d) (P : List (Fin d→Bool)) (a p : ℕ) (hP : P.length=a) (hap : a≤p)
    (j : Fin d→ℤ) (hj : ∃ x∈SuffixParent b o C P,
      nearShellAddress b (suffixCanonicalFloorOrigin b o C) (C.side/(2:ℝ)^p) x=j) :
    ∃ Q : List (Fin d→Bool), Q.length=p ∧ Q.take a=P ∧
      nearShellCell b (suffixCanonicalFloorOrigin b o C) (C.side/(2:ℝ)^p)
        (SuffixParent b o C P) j=SuffixParent b o C Q := by
  obtain ⟨x,hx,hjx⟩ := hj
  let x' : SuffixParent b o C P := ⟨x,hx⟩
  let l := suffixParentLeaf b o C P p x'
  have hl : l.val.length=p := l.property
  have hpre := suffixParentLeaf_prefix b o C P p a hP hap x'
  have hcode := (suffixCanonicalFloor_address_iff b o C l.val p hl x).mpr
    (suffixParentLeaf_mem b o C P p x')
  have hcode' : j=FrostmanCube.code l.val := hjx.symm.trans hcode
  refine ⟨l.val,hl,hpre,?_⟩
  ext y
  change (y∈SuffixParent b o C P ∧
    nearShellAddress b (suffixCanonicalFloorOrigin b o C) (C.side/(2:ℝ)^p) y=j) ↔ _
  rw [hcode',suffixCanonicalFloor_address_iff b o C l.val p hl y]
  constructor
  · exact And.right
  · intro hy
    refine ⟨?_,hy⟩
    have H := C.descend_take_subset l.val a hy
    rw [hpre] at H
    exact H

/-- Simultaneous actual child labels for all occupied floor cells. -/
theorem suffixCanonicalFloor_labels (b : OrthonormalBasis (Fin d) ℝ E) (o : E)
    (C : FrostmanCube d) (P : List (Fin d→Bool)) (a p : ℕ) (hP : P.length=a) (hap : a≤p)
    (s : Finset (Fin d→ℤ)) (hs : ∀ j∈s, ∃ x∈SuffixParent b o C P,
      nearShellAddress b (suffixCanonicalFloorOrigin b o C) (C.side/(2:ℝ)^p) x=j) :
    ∃ path : (Fin d→ℤ)→List (Fin d→Bool), ∀ j∈s, (path j).length=p ∧ (path j).take a=P ∧
      nearShellCell b (suffixCanonicalFloorOrigin b o C) (C.side/(2:ℝ)^p)
        (SuffixParent b o C P) j=SuffixParent b o C (path j) := by
  classical
  let path := fun j => if h : j∈s then Classical.choose (suffixCanonicalFloor_occupied b o C P a p hP hap j (hs j h)) else []
  refine ⟨path,?_⟩
  intro j hj
  simpa only [path,dif_pos hj] using Classical.choose_spec
    (suffixCanonicalFloor_occupied b o C P a p hP hap j (hs j hj))

end
end Falconer
