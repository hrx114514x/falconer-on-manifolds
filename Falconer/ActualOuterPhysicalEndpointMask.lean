import Falconer.ActualLowPhysicalEndpointJets
import Falconer.ActualOuterProfileSelection
open Set MeasureTheory Metric Filter
open scoped ENNReal BigOperators ContDiff
namespace Falconer
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
local instance (d N : ℕ) : Finite (FrostmanCube.GridLeaf d N) := Finite.of_injective
    (Equiv.vectorEquivFin (Fin d→Bool) N) (Equiv.vectorEquivFin _ _).injective
local instance (d N : ℕ) : Fintype (FrostmanCube.GridLeaf d N) := Fintype.ofFinite _
/-- The literal outer list at the common cutoff, including precisely
one extra parallel test [0,c]. Unlike the child lists this test is
not an originating descriptor of a nonterminal interval. -/
def outerMaskDescriptors (A : ℕ→ℝ) (q N c : ℕ) : Finset MaskDescriptor :=
  insert (c,c,false) (listedMaskDescriptors A q N c N)

theorem outerMaskDescriptors_card (A : ℕ→ℝ) (q N c : ℕ) :
    (outerMaskDescriptors A q N c).card≤(N+1)*((N+1)*2)+1 :=
  (Finset.card_insert_le _ _).trans (Nat.add_le_add_right (listedMaskDescriptors_card A q N c N) 1)

theorem outerMaskDescriptors_length (A : ℕ→ℝ) {q N c : ℕ} (hq : 0<q)
    (hc : c≤N) (hc4 : 4*c≤N) (d : MaskDescriptor)
    (hd : d∈outerMaskDescriptors A q N c) :
    d.1≤N ∧ 2*d.2.1≤N-c := by
  rcases Finset.mem_insert.mp hd with he|hm
  · subst d
    simp only [Prod.fst,Prod.snd]
    omega
  · obtain ⟨b,u,hb,hu,ho,_⟩ := (mem_listedMaskDescriptors_iff A q N c N d).mp hm
    have H := descriptor_origin_span hq ho.1
    omega

/-- Original endpoint outer-list symbol, extended to all of the
physical ambient chart by the canonical disjoint half-open grid.
This remains smooth in the angle on each actual spatial leaf. -/
def actualOuterPhysicalEndpointMask {d : ℕ} (N : ℕ)
    (b : OrthonormalBasis (Fin d) ℝ E) (o : E) (C : FrostmanCube d)
    (A : ℕ→ℝ) (q c i : ℕ) (F : FullAnchorTests (SuffixAnchorIndex d) E)
    (pole : DirectionSphere E) (z : E×E) : ℝ := by
  classical
  exact ∑ l : FrostmanCube.GridLeaf d N,
    if z.1∈suffixPhysicalCube b o (C.descend l.val) then
      ∏ desc∈outerMaskDescriptors A q N c,F.mask i (desc,l.val.take desc.1) pole z.2
    else 0
theorem actualOuterPhysicalEndpointMask_measurable {d : ℕ} (N : ℕ)
    (b : OrthonormalBasis (Fin d) ℝ E) (o : E) (C : FrostmanCube d)
    (A : ℕ→ℝ) (q c i : ℕ) (F : FullAnchorTests (SuffixAnchorIndex d) E)
    (pole : DirectionSphere E) :
    Measurable (actualOuterPhysicalEndpointMask N b o C A q c i F pole) := by
  classical
  unfold actualOuterPhysicalEndpointMask
  apply Finset.measurable_sum
  intro l hl
  exact (Finset.measurable_prod _ (fun desc _ => (F.mask_smooth i (desc,l.val.take desc.1) pole).continuous.measurable.comp measurable_snd)).ite
    ((suffixPhysicalCube_measurable b o _).preimage measurable_fst) measurable_const
theorem actualOuterPhysicalEndpointMask_leaf {d : ℕ} (N : ℕ)
    (b : OrthonormalBasis (Fin d) ℝ E) (o : E) (C : FrostmanCube d)
    (A : ℕ→ℝ) (q c i : ℕ) (F : FullAnchorTests (SuffixAnchorIndex d) E)
    (pole : DirectionSphere E) (x z : E) (l : FrostmanCube.GridLeaf d N)
    (hx : x∈suffixPhysicalCube b o (C.descend l.val)) :
    actualOuterPhysicalEndpointMask N b o C A q c i F pole (x,z) =
      ∏ desc∈outerMaskDescriptors A q N c,F.mask i (desc,l.val.take desc.1) pole z := by
  classical
  unfold actualOuterPhysicalEndpointMask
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
theorem actualOuterPhysicalEndpointMask_parent {d N : ℕ}
    (b : OrthonormalBasis (Fin d) ℝ E) (o : E) (C : FrostmanCube d) (P : List (Fin d→Bool))
    (A : ℕ→ℝ) (q c i : ℕ) (F : FullAnchorTests (SuffixAnchorIndex d) E)
    (pole : DirectionSphere E) (x : SuffixParent b o C P) (z : E) :
    actualOuterPhysicalEndpointMask N b o C A q c i F pole (x,z) =
      ∏ desc∈outerMaskDescriptors A q N c,F.mask i (desc,(suffixParentLeaf b o C P N x).val.take desc.1) pole z :=
  actualOuterPhysicalEndpointMask_leaf N b o C A q c i F pole x z _ (suffixParentLeaf_mem b o C P N x)
theorem actualOuterPhysicalEndpointMask_angle_smooth {d : ℕ} (N : ℕ)
    (b : OrthonormalBasis (Fin d) ℝ E) (o : E) (C : FrostmanCube d)
    (A : ℕ→ℝ) (q c i : ℕ) (F : FullAnchorTests (SuffixAnchorIndex d) E)
    (pole : DirectionSphere E) (x : E) :
    ContDiff ℝ ∞ (fun z=>actualOuterPhysicalEndpointMask N b o C A q c i F pole (x,z)) := by
  classical
  unfold actualOuterPhysicalEndpointMask
  apply ContDiff.sum
  intro l hl
  by_cases hx : x∈suffixPhysicalCube b o (C.descend l.val)
  · simp only [Prod.fst,Prod.snd,if_pos hx]
    exact contDiff_prod (fun desc _ => F.mask_smooth i (desc,l.val.take desc.1) pole)
  · simp only [Prod.fst,if_neg hx]
    exact contDiff_const
theorem actualOuterPhysicalEndpointMask_bounds {d : ℕ} (N : ℕ)
    (b : OrthonormalBasis (Fin d) ℝ E) (o : E) (C : FrostmanCube d)
    (A : ℕ→ℝ) (q c i : ℕ) (F : FullAnchorTests (SuffixAnchorIndex d) E)
    (pole : DirectionSphere E) (x : E) (z : DirectionSphere E) :
    0≤actualOuterPhysicalEndpointMask N b o C A q c i F pole (x,z) ∧
      actualOuterPhysicalEndpointMask N b o C A q c i F pole (x,z)≤1 := by
  classical
  by_cases hx : x∈suffixPhysicalCube b o C
  · obtain ⟨l,hl,hxl⟩ := C.exists_descend hx N
    rw [actualOuterPhysicalEndpointMask_leaf N b o C A q c i F pole x z ⟨l,hl⟩ hxl]
    constructor
    · exact Finset.prod_nonneg (fun j _=> (F.mask_bounds i (j,l.take j.1) pole z).1)
    · calc
        _ ≤ ∏ _j∈outerMaskDescriptors A q N c,(1:ℝ) := Finset.prod_le_prod
          (fun j _=>(F.mask_bounds i (j,l.take j.1) pole z).1)
          (fun j _=>(F.mask_bounds i (j,l.take j.1) pole z).2)
        _ = 1 := by simp
  · have he : actualOuterPhysicalEndpointMask N b o C A q c i F pole (x,z)=0 := by
      unfold actualOuterPhysicalEndpointMask
      exact Finset.sum_eq_zero fun l _=>if_neg (fun h=>hx (C.descend_subset l.val h))
    rw [he]
    norm_num

theorem actualOuterPhysicalEndpointMask_plateau {d N : ℕ} [Nontrivial E]
    (b : OrthonormalBasis (Fin d) ℝ E) (o : E) (C : FrostmanCube d) (P : List (Fin d→Bool))
    (A : ℕ→ℝ) (q c i : ℕ) (F : FullAnchorTests (SuffixAnchorIndex d) E)
    (pole : DirectionSphere E) (x : SuffixParent b o C P) (z : DirectionSphere E)
    (h : ∀ desc∈outerMaskDescriptors A q N c,z∈F.good i (desc,(suffixParentLeaf b o C P N x).val.take desc.1)) :
    actualOuterPhysicalEndpointMask N b o C A q c i F pole (x,z)=1 := by
  rw [actualOuterPhysicalEndpointMask_parent b o C P A q c i F pole x]
  exact Finset.prod_eq_one (fun desc hd=>F.mask_plateau i _ pole z (h desc hd))

theorem actualOuterPhysicalEndpointMask_child_list_eq {d N : ℕ} [Nontrivial E]
    (b : OrthonormalBasis (Fin d) ℝ E) (o : E) (C : FrostmanCube d) (P : List (Fin d→Bool))
    (A : ℕ→ℝ) (q c i : ℕ) (F : FullAnchorTests (SuffixAnchorIndex d) E)
    (pole : DirectionSphere E) (x : SuffixParent b o C P) (z : E)
    (hq : 0<q) :
    actualOuterPhysicalEndpointMask N b o C A q c i F pole (x,z)=
      F.mask i ((c,c,false),(suffixParentLeaf b o C P N x).val.take c) pole z*
      actualLowPhysicalEndpointMask N b o C A q c N i F pole (x,z) := by
  have hnot : (c,c,false)∉listedMaskDescriptors A q N c N := by
    intro hmem
    obtain ⟨b',u,hb,hu,ho,_⟩ :=
      (mem_listedMaskDescriptors_iff A q N c N (c,c,false)).mp hmem
    have H := descriptor_origin_span hq ho.1
    have Hpos := ho.1.2.2.2.1
    omega
  rw [actualOuterPhysicalEndpointMask_parent b o C P A q c i F pole x,
    actualLowPhysicalEndpointMask_parent b o C P A q c N i F pole x]
  unfold outerMaskDescriptors
  rw [Finset.prod_insert hnot]
end
end Falconer
