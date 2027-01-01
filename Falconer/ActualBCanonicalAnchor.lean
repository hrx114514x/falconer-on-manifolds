import Falconer.ActualSuffixCanonicalGrid
import Falconer.ActualAnchoredAngularJets
import Mathlib.Data.Vector.Basic

open Set Metric MeasureTheory Filter
open scoped ContDiff BigOperators
namespace Falconer
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]
  {d N : ℕ}

/-- Only prefixes of actual finest original dyadic leaves occur as
anchors. This finite range gives measurable lookup without replacing
the full original test law. -/
def BCanonicalAnchor (d N : ℕ) :=
  Set.range (fun z : Fin (N+1)×FrostmanCube.GridLeaf d N => z.2.val.take z.1.val)

instance (d N : ℕ) : Finite (BCanonicalAnchor d N) := by
  letI : Finite (FrostmanCube.GridLeaf d N) := Finite.of_injective
    (Equiv.vectorEquivFin (Fin d→Bool) N) (Equiv.vectorEquivFin _ _).injective
  exact Finite.Set.finite_range _

def bCanonicalAnchor (g : ℕ) (l : FrostmanCube.GridLeaf d N) : BCanonicalAnchor d N :=
  ⟨l.val.take (min g N),⟨(⟨min g N, by omega⟩,l),rfl⟩⟩

theorem bCanonicalAnchor_val (g : ℕ) (l : FrostmanCube.GridLeaf d N) :
    (bCanonicalAnchor g l).val=l.val.take g := by
  change l.val.take (min g N)=l.val.take g
  by_cases h : g≤N
  · rw [min_eq_left h]
  · rw [min_eq_right (by omega),List.take_of_length_le (by rw [l.property]),
      List.take_of_length_le (by rw [l.property]; omega)]

theorem bCanonicalAnchor_reached {p : ℕ} {l l' : FrostmanCube.GridLeaf d N}
    (he : l.val.take p=l'.val.take p) {g : ℕ} (hg : g≤p) :
    bCanonicalAnchor g l=bCanonicalAnchor g l' := by
  apply Subtype.ext
  rw [bCanonicalAnchor_val,bCanonicalAnchor_val]
  simpa [List.take_take,min_eq_left hg] using congrArg (List.take g) he

/-- Reindexing restricts only the index domain to actual prefixes,
never the original test's count or probability law. -/
def FullAnchorTests.toBAnchor (F : FullAnchorTests (MaskDescriptor×List (Fin d→Bool)) E) (N : ℕ) :
    FullAnchorTests (MaskDescriptor×BCanonicalAnchor d N) E where
  good n i := F.good n (i.1,i.2.val)
  radius i := F.radius (i.1,i.2.val)
  radius_pos i := F.radius_pos _
  antipodal n i w := F.antipodal n _ w
  buffer n i w v := F.buffer n _ w v

/-- A total measurable finest-leaf lookup on the actual ambient
coordinate space. The outside default is irrelevant to every
original class restricted to the base cube. -/
def bCanonicalAmbientLeaf (b : OrthonormalBasis (Fin d) ℝ E) (o : E) (C : FrostmanCube d)
    (N : ℕ) (x : E) : FrostmanCube.GridLeaf d N := by
  classical
  exact if hx : x∈suffixPhysicalCube b o C then
    suffixCanonicalLeaf b o C (fun z : suffixPhysicalCube b o C => (z:E)) (fun z => z.property) N ⟨x,hx⟩
  else ⟨List.replicate N (fun _ => false),by simp⟩

theorem bCanonicalAmbientLeaf_mem (b : OrthonormalBasis (Fin d) ℝ E) (o : E) (C : FrostmanCube d)
    (N : ℕ) (x : E) (hx : x∈suffixPhysicalCube b o C) :
    x∈suffixPhysicalCube b o (C.descend (bCanonicalAmbientLeaf b o C N x).val) := by
  classical
  rw [bCanonicalAmbientLeaf,dif_pos hx]
  exact suffixCanonicalLeaf_mem b o C (fun z : suffixPhysicalCube b o C => (z:E)) (fun z => z.property) N ⟨x,hx⟩

def bCanonicalAmbientAnchor (b : OrthonormalBasis (Fin d) ℝ E) (o : E) (C : FrostmanCube d)
    (N : ℕ) (D : MaskDescriptor) (x : E) : BCanonicalAnchor d N :=
  bCanonicalAnchor D.1 (bCanonicalAmbientLeaf b o C N x)

theorem bCanonicalAmbientAnchor_fibre_measurable
    (b : OrthonormalBasis (Fin d) ℝ E) (o : E) (C : FrostmanCube d)
    (N : ℕ) (D : MaskDescriptor) (hD : D.1≤N) (k : BCanonicalAnchor d N) :
    MeasurableSet {x | bCanonicalAmbientAnchor b o C N D x=k} := by
  classical
  let Z := suffixPhysicalCube b o C
  let l₀ : FrostmanCube.GridLeaf d N := ⟨List.replicate N (fun _=>false),by simp⟩
  let k₀ := bCanonicalAnchor D.1 l₀
  have hl (x : E) (hx : x∈Z) :
      bCanonicalAmbientAnchor b o C N D x=k ↔
        k.val.length=D.1 ∧ x∈suffixPhysicalCube b o (C.descend k.val) := by
    let leaf := bCanonicalAmbientLeaf b o C N x
    have hm := bCanonicalAmbientLeaf_mem b o C N x hx
    have hlen : (leaf.val.take D.1).length=D.1 := by simp [leaf.property,min_eq_left hD]
    change bCanonicalAnchor D.1 leaf=k ↔ _
    constructor
    · intro he
      have he' : leaf.val.take D.1=k.val := (bCanonicalAnchor_val _ _).symm.trans (congrArg Subtype.val he)
      exact ⟨he' ▸ hlen,he' ▸ suffixPhysicalCube_prefix b o C leaf D.1 hm⟩
    · rintro ⟨hk,hxk⟩
      apply Subtype.ext
      rw [bCanonicalAnchor_val]
      exact C.descend_eq_of_mem _ _ (hlen.trans hk.symm) (suffixPhysicalCube_prefix b o C leaf D.1 hm) hxk
  have hout (x : E) (hx : x∉Z) : bCanonicalAmbientAnchor b o C N D x=k₀ := by
    unfold bCanonicalAmbientAnchor bCanonicalAmbientLeaf
    rw [dif_neg hx]
  have he : {x | bCanonicalAmbientAnchor b o C N D x=k} =
      (Z∩(if k.val.length=D.1 then suffixPhysicalCube b o (C.descend k.val) else ∅)) ∪
        (if k₀=k then Zᶜ else ∅) := by
    ext x
    by_cases hx : x∈Z
    · rw [show x∈{x | bCanonicalAmbientAnchor b o C N D x=k} ↔ _ from hl x hx]
      by_cases hk : k.val.length=D.1 <;> by_cases hk' : k₀=k <;> simp [hx,hk,hk']
    · rw [show x∈{x | bCanonicalAmbientAnchor b o C N D x=k} ↔ k₀=k by simp [hout x hx]]
      by_cases hk : k.val.length=D.1 <;> by_cases hk' : k₀=k <;> simp [hx,hk,hk']
  rw [he]
  have hZ : MeasurableSet Z := suffixPhysicalCube_measurable b o C
  apply MeasurableSet.union
  · apply hZ.inter
    split_ifs
    · exact suffixPhysicalCube_measurable b o _
    · exact MeasurableSet.empty
  · split_ifs
    · exact hZ.compl
    · exact MeasurableSet.empty

/-- On an actual half-open child cube, every reached original anchor
lookup is constant. The proof uses the exact canonical finest leaf
rather than a nearby center or a new test. -/
theorem bCanonicalAmbientAnchor_child_const
    (b : OrthonormalBasis (Fin d) ℝ E) (o : E) (C : FrostmanCube d)
    (N p : ℕ) (hp : p≤N) (path : List (Fin d→Bool)) (hlen : path.length=p)
    (D : MaskDescriptor) (hD : D.1≤p)
    {x y : E} (hx : x∈suffixPhysicalCube b o (C.descend path))
    (hy : y∈suffixPhysicalCube b o (C.descend path)) :
    bCanonicalAmbientAnchor b o C N D x=bCanonicalAmbientAnchor b o C N D y := by
  have hbase (z : E) (hz : z∈suffixPhysicalCube b o (C.descend path)) : z∈suffixPhysicalCube b o C :=
    C.descend_subset path hz
  have hpref (z : E) (hz : z∈suffixPhysicalCube b o (C.descend path)) :
      (bCanonicalAmbientLeaf b o C N z).val.take p=path := by
    let l := bCanonicalAmbientLeaf b o C N z
    exact C.descend_eq_of_mem _ _ (by simp [l.property,hp,hlen,min_eq_left hp])
      (suffixPhysicalCube_prefix b o C l p (bCanonicalAmbientLeaf_mem b o C N z (hbase z hz))) hz
  exact bCanonicalAnchor_reached ((hpref x hx).trans (hpref y hy).symm) hD

end
end Falconer
