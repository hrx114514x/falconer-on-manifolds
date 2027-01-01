import Falconer.ActualSuffixCanonicalGrid

open Set Metric
namespace Falconer
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {d : ℕ}

abbrev SuffixParent (b : OrthonormalBasis (Fin d) ℝ E) (o : E)
    (C : FrostmanCube d) (P : List (Fin d→Bool)) :=
  suffixPhysicalCube b o (C.descend P)

def suffixParentLeaf (b : OrthonormalBasis (Fin d) ℝ E) (o : E)
    (C : FrostmanCube d) (P : List (Fin d→Bool)) (N : ℕ) :
    SuffixParent b o C P → FrostmanCube.GridLeaf d N :=
  suffixCanonicalLeaf b o C Subtype.val (fun x => C.descend_subset P x.property) N

theorem suffixParentLeaf_mem (b : OrthonormalBasis (Fin d) ℝ E) (o : E)
    (C : FrostmanCube d) (P : List (Fin d→Bool)) (N : ℕ) (x : SuffixParent b o C P) :
    (x:E)∈suffixPhysicalCube b o (C.descend (suffixParentLeaf b o C P N x).val) :=
  suffixCanonicalLeaf_mem b o C Subtype.val (fun x => C.descend_subset P x.property) N x

theorem suffixParentLeaf_prefix (b : OrthonormalBasis (Fin d) ℝ E) (o : E)
    (C : FrostmanCube d) (P : List (Fin d→Bool)) (N a : ℕ)
    (hP : P.length=a) (ha : a≤N) (x : SuffixParent b o C P) :
    (suffixParentLeaf b o C P N x).val.take a=P := by
  let l := suffixParentLeaf b o C P N x
  exact C.descend_eq_of_mem _ _ (by rw [List.length_take,l.property,Nat.min_eq_left ha,hP])
    (suffixPhysicalCube_prefix b o C l a (suffixParentLeaf_mem b o C P N x)) x.property

theorem suffixParentLeaf_descendant (b : OrthonormalBasis (Fin d) ℝ E) (o : E)
    (C : FrostmanCube d) (P : List (Fin d→Bool)) (N a p : ℕ)
    (hP : P.length=a) (hap : a≤p) (hpN : p≤N) (x : SuffixParent b o C P) :
    suffixPhysicalCube b o (C.descend ((suffixParentLeaf b o C P N x).val.take p))⊆
      SuffixParent b o C P := by
  intro y hy
  have H := C.descend_take_subset ((suffixParentLeaf b o C P N x).val.take p) a hy
  rw [List.take_take,Nat.min_eq_left hap,suffixParentLeaf_prefix b o C P N a hP (hap.trans hpN)] at H
  exact H

end
end Falconer
