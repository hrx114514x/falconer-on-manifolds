import Falconer.ActualLowNamedStop
open Set MeasureTheory Metric Filter
open scoped ENNReal BigOperators ContDiff
namespace Falconer
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
local instance (d N : ℕ) : Finite (FrostmanCube.GridLeaf d N) := Finite.of_injective
    (Equiv.vectorEquivFin (Fin d→Bool) N) (Equiv.vectorEquivFin _ _).injective
local instance (d N : ℕ) : Fintype (FrostmanCube.GridLeaf d N) := Fintype.ofFinite _
/-- Original endpoint full-list symbol, extended to all of the
physical ambient chart by the canonical disjoint half-open grid.
This remains smooth in the angle on each actual spatial leaf. -/
def actualLowPhysicalEndpointMask {d : ℕ} (N : ℕ)
    (b : OrthonormalBasis (Fin d) ℝ E) (o : E) (C : FrostmanCube d)
    (A : ℕ→ℝ) (q a t i : ℕ) (F : FullAnchorTests (SuffixAnchorIndex d) E)
    (pole : DirectionSphere E) (z : E×E) : ℝ := by
  classical
  exact ∑ l : FrostmanCube.GridLeaf d N,
    if z.1∈suffixPhysicalCube b o (C.descend l.val) then
      ∏ desc∈listedMaskDescriptors A q N a t,F.mask i (desc,l.val.take desc.1) pole z.2
    else 0
theorem actualLowPhysicalEndpointMask_measurable {d : ℕ} (N : ℕ)
    (b : OrthonormalBasis (Fin d) ℝ E) (o : E) (C : FrostmanCube d)
    (A : ℕ→ℝ) (q a t i : ℕ) (F : FullAnchorTests (SuffixAnchorIndex d) E)
    (pole : DirectionSphere E) :
    Measurable (actualLowPhysicalEndpointMask N b o C A q a t i F pole) := by
  classical
  unfold actualLowPhysicalEndpointMask
  apply Finset.measurable_sum
  intro l hl
  exact (Finset.measurable_prod _ (fun desc _ => (F.mask_smooth i (desc,l.val.take desc.1) pole).continuous.measurable.comp measurable_snd)).ite
    ((suffixPhysicalCube_measurable b o _).preimage measurable_fst) measurable_const
theorem actualLowPhysicalEndpointMask_leaf {d : ℕ} (N : ℕ)
    (b : OrthonormalBasis (Fin d) ℝ E) (o : E) (C : FrostmanCube d)
    (A : ℕ→ℝ) (q a t i : ℕ) (F : FullAnchorTests (SuffixAnchorIndex d) E)
    (pole : DirectionSphere E) (x z : E) (l : FrostmanCube.GridLeaf d N)
    (hx : x∈suffixPhysicalCube b o (C.descend l.val)) :
    actualLowPhysicalEndpointMask N b o C A q a t i F pole (x,z) =
      ∏ desc∈listedMaskDescriptors A q N a t,F.mask i (desc,l.val.take desc.1) pole z := by
  classical
  unfold actualLowPhysicalEndpointMask
  rw [Finset.sum_eq_single l]
  · simp [hx]
  · intro l' hl' hne
    have hn : x∉suffixPhysicalCube b o (C.descend l'.val) := by
      intro h
      apply hne
      apply Subtype.ext
      exact C.descend_eq_of_mem _ _ (by rw [l'.property,l.property]) h hx
    simp [hn]
  · simp
theorem actualLowPhysicalEndpointMask_parent {d N : ℕ}
    (b : OrthonormalBasis (Fin d) ℝ E) (o : E) (C : FrostmanCube d) (P : List (Fin d→Bool))
    (A : ℕ→ℝ) (q a t i : ℕ) (F : FullAnchorTests (SuffixAnchorIndex d) E)
    (pole : DirectionSphere E) (x : SuffixParent b o C P) (z : E) :
    actualLowPhysicalEndpointMask N b o C A q a t i F pole (x,z) =
      ∏ desc∈listedMaskDescriptors A q N a t,F.mask i (desc,(suffixParentLeaf b o C P N x).val.take desc.1) pole z :=
  actualLowPhysicalEndpointMask_leaf N b o C A q a t i F pole x z _ (suffixParentLeaf_mem b o C P N x)
theorem actualLowPhysicalEndpointMask_angle_smooth {d : ℕ} (N : ℕ)
    (b : OrthonormalBasis (Fin d) ℝ E) (o : E) (C : FrostmanCube d)
    (A : ℕ→ℝ) (q a t i : ℕ) (F : FullAnchorTests (SuffixAnchorIndex d) E)
    (pole : DirectionSphere E) (x : E) :
    ContDiff ℝ ∞ (fun z=>actualLowPhysicalEndpointMask N b o C A q a t i F pole (x,z)) := by
  classical
  unfold actualLowPhysicalEndpointMask
  apply ContDiff.sum
  intro l hl
  by_cases hx : x∈suffixPhysicalCube b o (C.descend l.val)
  · simp only [Prod.fst,Prod.snd,if_pos hx]
    exact contDiff_prod (fun desc _ => F.mask_smooth i (desc,l.val.take desc.1) pole)
  · simp only [Prod.fst,if_neg hx]
    exact contDiff_const
theorem actualLowPhysicalEndpointMask_bounds {d : ℕ} (N : ℕ)
    (b : OrthonormalBasis (Fin d) ℝ E) (o : E) (C : FrostmanCube d)
    (A : ℕ→ℝ) (q a t i : ℕ) (F : FullAnchorTests (SuffixAnchorIndex d) E)
    (pole : DirectionSphere E) (x : E) (z : DirectionSphere E) :
    0≤actualLowPhysicalEndpointMask N b o C A q a t i F pole (x,z) ∧
      actualLowPhysicalEndpointMask N b o C A q a t i F pole (x,z)≤1 := by
  classical
  by_cases hx : x∈suffixPhysicalCube b o C
  · obtain ⟨l,hl,hxl⟩ := C.exists_descend hx N
    rw [actualLowPhysicalEndpointMask_leaf N b o C A q a t i F pole x z ⟨l,hl⟩ hxl]
    constructor
    · exact Finset.prod_nonneg (fun j _=> (F.mask_bounds i (j,l.take j.1) pole z).1)
    · calc
        _ ≤ ∏ _j∈listedMaskDescriptors A q N a t,(1:ℝ) := Finset.prod_le_prod
          (fun j _=>(F.mask_bounds i (j,l.take j.1) pole z).1)
          (fun j _=>(F.mask_bounds i (j,l.take j.1) pole z).2)
        _ = 1 := by simp
  · have he : actualLowPhysicalEndpointMask N b o C A q a t i F pole (x,z)=0 := by
      unfold actualLowPhysicalEndpointMask
      exact Finset.sum_eq_zero fun l _=>if_neg (fun h=>hx (C.descend_subset l.val h))
    rw [he]
    norm_num
/-- A full original weighted state uses the exact product of these
two physically defined endpoint symbols at the actual direction. -/
theorem actualLowFullMask_eq_physical {d N : ℕ}
    (b : OrthonormalBasis (Fin d) ℝ E) (o : E) (C : FrostmanCube d) (P Q : List (Fin d→Bool))
    (A : ℕ→ℝ) (q a t i : ℕ) (F : FullAnchorTests (SuffixAnchorIndex d) E)
    (pole : DirectionSphere E)
    (w : SuffixParent b o C P×SuffixParent b o C Q→DirectionSphere E)
    (xy : SuffixParent b o C P×SuffixParent b o C Q) :
    actualLowFullMask A q a t i F pole (suffixParentLeaf b o C P N) (suffixParentLeaf b o C Q N) w xy =
      actualLowPhysicalEndpointMask N b o C A q a t i F pole (xy.1,w xy)*
      actualLowPhysicalEndpointMask N b o C A q a t i F pole (xy.2,w xy) := by
  rw [actualLowPhysicalEndpointMask_parent b o C P A q a t i F pole xy.1,
    actualLowPhysicalEndpointMask_parent b o C Q A q a t i F pole xy.2]
  rfl
end
end Falconer
