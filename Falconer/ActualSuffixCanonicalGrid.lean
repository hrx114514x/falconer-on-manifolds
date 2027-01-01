import Falconer.ActualSuffixCubeGeometry

open Set MeasureTheory
open scoped BigOperators
namespace Falconer
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {d N : ℕ}

theorem suffixPhysicalCube_measurable (b : OrthonormalBasis (Fin d) ℝ E)
    (o : E) (C : FrostmanCube d) : MeasurableSet (suffixPhysicalCube b o C) := by
  have H : suffixPhysicalCube b o C =
      ⋂ i : Fin d, (fun x : E => b.repr (x-o) i) ⁻¹' Ico (C.origin i) (C.origin i+C.side) := by
    ext x
    simp [suffixPhysicalCube,nearShellCoordinates,FrostmanCube.carrier]
  rw [H]
  apply MeasurableSet.iInter
  intro i
  exact measurableSet_Ico.preimage (show Continuous (fun x : E => b.repr (x-o) i) from by fun_prop).measurable

/-- Actual finest leaf selection on any embedded subset of the
original half-open cube. The unique leaf is independent of all tests. -/
def suffixCanonicalLeaf (b : OrthonormalBasis (Fin d) ℝ E) (o : E) (C : FrostmanCube d)
    {X : Type*} (f : X→E) (h : ∀ x, f x∈suffixPhysicalCube b o C)
    (N : ℕ) (x : X) : FrostmanCube.GridLeaf d N :=
  ⟨Classical.choose (C.exists_descend (h x) N),
    (Classical.choose_spec (C.exists_descend (h x) N)).1⟩

theorem suffixCanonicalLeaf_mem (b : OrthonormalBasis (Fin d) ℝ E) (o : E) (C : FrostmanCube d)
    {X : Type*} (f : X→E) (h : ∀ x, f x∈suffixPhysicalCube b o C)
    (N : ℕ) (x : X) :
    f x∈suffixPhysicalCube b o (C.descend (suffixCanonicalLeaf b o C f h N x).val) :=
  (Classical.choose_spec (C.exists_descend (h x) N)).2

/-- A true leaf prefix fibre is exactly the preimage of its original
half-open cube. This also proves measurability for all anchor lookups. -/
theorem suffixDepthPrefix_fibre
    (b : OrthonormalBasis (Fin d) ℝ E) (o : E) (C : FrostmanCube d)
    {X : Type*} (f : X→E) (leaf : X→FrostmanCube.GridLeaf d N)
    (h : ∀ x, f x∈suffixPhysicalCube b o (C.descend (leaf x).val))
    (p : ℕ) (hp : p≤N) (z : SuffixDepthPrefix d N p) :
    {x | suffixDepthPrefix (p:=p) (leaf x)=z} =
      f ⁻¹' suffixPhysicalCube b o (C.descend z.val) := by
  ext x
  constructor
  · intro hx
    have he : (leaf x).val.take p=z.val := congrArg Subtype.val hx
    exact he ▸ suffixPhysicalCube_prefix b o C (leaf x) p (h x)
  · intro hx
    apply Subtype.ext
    change (leaf x).val.take p=z.val
    have hzlen : z.val.length=p := by
      obtain ⟨l,hl⟩ := z.property
      rw [← hl,List.length_take,l.property,Nat.min_eq_left hp]
    exact C.descend_eq_of_mem _ _ (by rw [List.length_take,(leaf x).property,Nat.min_eq_left hp,hzlen])
      (suffixPhysicalCube_prefix b o C (leaf x) p (h x)) hx

theorem suffixDepthPrefix_fibre_measurable
    (b : OrthonormalBasis (Fin d) ℝ E) (o : E) (C : FrostmanCube d)
    {X : Type*} [MeasurableSpace X] (f : X→E) (hf : Measurable f)
    (leaf : X→FrostmanCube.GridLeaf d N)
    (h : ∀ x, f x∈suffixPhysicalCube b o (C.descend (leaf x).val))
    (p : ℕ) (hp : p≤N) (z : SuffixDepthPrefix d N p) :
    MeasurableSet {x | suffixDepthPrefix (p:=p) (leaf x)=z} := by
  rw [suffixDepthPrefix_fibre b o C f leaf h p hp z]
  exact (suffixPhysicalCube_measurable b o _).preimage hf

/-- Each canonical witnessed product is in the corresponding depth-p
descendant of the given original separated depth-a parent cubes.
Its true midpoint, source geometry and exact side are thus automatic. -/
theorem suffix_canonical_witness_geometry
    (b : OrthonormalBasis (Fin d) ℝ E) (o : E) (C : FrostmanCube d) (Z : Set E)
    {X Y : Type*} (f : X→E) (g : Y→E)
    (leafX : X→FrostmanCube.GridLeaf d N) (leafY : Y→FrostmanCube.GridLeaf d N)
    (hX : ∀ x, f x∈suffixPhysicalCube b o (C.descend (leafX x).val))
    (hY : ∀ y, g y∈suffixPhysicalCube b o (C.descend (leafY y).val))
    (a p : ℕ) (hap : a≤p) (hpN : p≤N) {sep : ℝ} (hsep : 0<sep)
    (P Q : List (Fin d→Bool))
    (hP : ∀ x, (leafX x).val.take a=P)
    (hQ : ∀ y, (leafY y).val.take a=Q)
    (hPZ : suffixPhysicalCube b o (C.descend P)⊆Z)
    (hQZ : suffixPhysicalCube b o (C.descend Q)⊆Z)
    (hseparated : ∀ x∈suffixPhysicalCube b o (C.descend P),
      ∀ y∈suffixPhysicalCube b o (C.descend Q),
      sep*(2:ℝ)^(-(a:ℝ))≤dist y x)
    (G : Set (X×Y))
    (j : suffixWitnessIndex (fun x => suffixDepthPrefix (p:=p) (leafX x))
      (fun y => suffixDepthPrefix (p:=p) (leafY y)) G) :
    let C₂ := C.descend ((leafY (suffixWitnessPoint j).2).val.take p)
    SuffixPhysicalCellGeometry Z (f '' suffixWitnessX j) (g '' suffixWitnessY j)
      a p sep (2*(Real.sqrt d+1)*C.side) (f (suffixWitnessPoint j).1)
      (g (suffixWitnessPoint j).2) (suffixPhysicalCentre b o C₂) := by
  let C₁ := C.descend ((leafX (suffixWitnessPoint j).1).val.take p)
  let C₂ := C.descend ((leafY (suffixWitnessPoint j).2).val.take p)
  obtain ⟨hax,hay⟩ := suffix_depth_witness_anchor leafX leafY G j
  have hX₁ : f '' suffixWitnessX j⊆suffixPhysicalCube b o C₁ := by
    rintro _ ⟨x,hx,rfl⟩
    change f x∈suffixPhysicalCube b o (C.descend ((leafX (suffixWitnessPoint j).1).val.take p))
    rw [hax x hx]
    exact suffixPhysicalCube_prefix b o C (leafX x) p (hX x)
  have hY₂ : g '' suffixWitnessY j⊆suffixPhysicalCube b o C₂ := by
    rintro _ ⟨y,hy,rfl⟩
    change g y∈suffixPhysicalCube b o (C.descend ((leafY (suffixWitnessPoint j).2).val.take p))
    rw [hay y hy]
    exact suffixPhysicalCube_prefix b o C (leafY y) p (hY y)
  have hsub₁ : suffixPhysicalCube b o C₁⊆suffixPhysicalCube b o (C.descend P) := by
    intro x hx
    have H := C.descend_take_subset ((leafX (suffixWitnessPoint j).1).val.take p) a hx
    rw [List.take_take,Nat.min_eq_left hap,hP] at H
    exact H
  have hsub₂ : suffixPhysicalCube b o C₂⊆suffixPhysicalCube b o (C.descend Q) := by
    intro y hy
    have H := C.descend_take_subset ((leafY (suffixWitnessPoint j).2).val.take p) a hy
    rw [List.take_take,Nat.min_eq_left hap,hQ] at H
    exact H
  have hside (l : FrostmanCube.GridLeaf d N) :
      (C.descend (l.val.take p)).side=C.side*(2:ℝ)^(-(p:ℝ)) := by
    rw [C.descend_side,List.length_take,l.property,Nat.min_eq_left hpN,
      Real.rpow_neg (by norm_num : (0:ℝ)≤2),Real.rpow_natCast,div_eq_mul_inv]
  exact suffixPhysicalCellGeometry_of_cubes b o Z _ _ C₁ C₂ a p sep C.side C.pos hsep
    (hside _) (hside _) hX₁ hY₂ (hsub₁.trans hPZ) (hsub₂.trans hQZ)
    (fun x hx y hy => hseparated x (hsub₁ hx) y (hsub₂ hy)) _ _
    ⟨_,(suffixWitnessPoint_mem j).2.1,rfl⟩
    ⟨_,(suffixWitnessPoint_mem j).2.2,rfl⟩
end
end Falconer
