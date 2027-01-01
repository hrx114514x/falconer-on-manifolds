import Falconer.ActualSuffixParentData
import Falconer.ActualSuffixWitnessRectangles
open Set MeasureTheory Metric Filter
open scoped ENNReal BigOperators
namespace Falconer
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
/-- The original full descriptor list is evaluated at the original
anchors and stationary direction. Neither endpoint is reconditioned. -/
def actualLowFullMask {X Y : Type*} {d N : ℕ} (A : ℕ→ℝ) (q a t i : ℕ)
    (F : FullAnchorTests (MaskDescriptor × List (Fin d→Bool)) E)
    (pole : DirectionSphere E)
    (leafX : X→FrostmanCube.GridLeaf d N) (leafY : Y→FrostmanCube.GridLeaf d N)
    (w : X×Y→DirectionSphere E) (p : X×Y) : ℝ :=
  (∏ desc ∈ listedMaskDescriptors A q N a t,F.mask i (desc,(leafX p.1).val.take desc.1) pole (w p))*
  (∏ desc ∈ listedMaskDescriptors A q N a t,F.mask i (desc,(leafY p.2).val.take desc.1) pole (w p))
theorem actualLowFullMask_bounds {X Y : Type*} {d N : ℕ} (A : ℕ→ℝ) (q a t i : ℕ)
    (F : FullAnchorTests (MaskDescriptor × List (Fin d→Bool)) E)
    (pole : DirectionSphere E)
    (leafX : X→FrostmanCube.GridLeaf d N) (leafY : Y→FrostmanCube.GridLeaf d N)
    (w : X×Y→DirectionSphere E) (p : X×Y) :
    0≤actualLowFullMask A q a t i F pole leafX leafY w p ∧
      actualLowFullMask A q a t i F pole leafX leafY w p≤1 := by
  unfold actualLowFullMask
  have h₁ := Finset.prod_nonneg (s:=listedMaskDescriptors A q N a t)
    (fun desc _ => (F.mask_bounds i (desc,(leafX p.1).val.take desc.1) pole (w p)).1)
  have h₂ := Finset.prod_nonneg (s:=listedMaskDescriptors A q N a t)
    (fun desc _ => (F.mask_bounds i (desc,(leafY p.2).val.take desc.1) pole (w p)).1)
  have h₃ : (∏ desc ∈ listedMaskDescriptors A q N a t,F.mask i (desc,(leafX p.1).val.take desc.1) pole (w p))≤1 := by
    calc
      _ ≤ ∏ _desc ∈ listedMaskDescriptors A q N a t,(1:ℝ) := Finset.prod_le_prod
        (fun desc _ => (F.mask_bounds i (desc,(leafX p.1).val.take desc.1) pole (w p)).1)
        (fun desc _ => (F.mask_bounds i (desc,(leafX p.1).val.take desc.1) pole (w p)).2)
      _ = 1 := by simp
  have h₄ : (∏ desc ∈ listedMaskDescriptors A q N a t,F.mask i (desc,(leafY p.2).val.take desc.1) pole (w p))≤1 := by
    calc
      _ ≤ ∏ _desc ∈ listedMaskDescriptors A q N a t,(1:ℝ) := Finset.prod_le_prod
        (fun desc _ => (F.mask_bounds i (desc,(leafY p.2).val.take desc.1) pole (w p)).1)
        (fun desc _ => (F.mask_bounds i (desc,(leafY p.2).val.take desc.1) pole (w p)).2)
      _ = 1 := by simp
  exact ⟨mul_nonneg h₁ h₂, by simpa using mul_le_mul h₃ h₄ h₂ zero_le_one⟩
theorem actualLowFullMask_plateau {X Y : Type*} {d N : ℕ} [Nontrivial E]
    (A : ℕ→ℝ) (q a t i : ℕ)
    (F : FullAnchorTests (MaskDescriptor × List (Fin d→Bool)) E)
    (pole : DirectionSphere E)
    (leafX : X→FrostmanCube.GridLeaf d N) (leafY : Y→FrostmanCube.GridLeaf d N)
    (w : X×Y→DirectionSphere E) (p : X×Y)
    (hp : p∈actualSuffixTestRelation A q a t i F leafX leafY w) :
    actualLowFullMask A q a t i F pole leafX leafY w p=1 := by
  unfold actualLowFullMask
  rw [Finset.prod_eq_one (fun j hj => F.mask_plateau i _ pole _ (hp j hj).1),
    Finset.prod_eq_one (fun j hj => F.mask_plateau i _ pole _ (hp j hj).2),one_mul]
theorem actualLowFullMask_nested_support {X Y : Type*} {d N : ℕ}
    (A : ℕ→ℝ) (q a t v i : ℕ) (hvt : v≤t)
    (F : FullAnchorTests (MaskDescriptor × List (Fin d→Bool)) E)
    (pole : DirectionSphere E)
    (leafX : X→FrostmanCube.GridLeaf d N) (leafY : Y→FrostmanCube.GridLeaf d N)
    (w : X×Y→DirectionSphere E) (p : X×Y)
    (hp : actualLowFullMask A q a t i F pole leafX leafY w p≠0) :
    p∈actualSuffixTestRelation A q a v (i+1) F leafX leafY w := by
  intro desc hd
  have hd' := listedMaskDescriptors_nested A q N (le_refl a) hvt hd
  have hx : (∏ j∈listedMaskDescriptors A q N a t,F.mask i (j,(leafX p.1).val.take j.1) pole (w p))≠0 :=
    fun he=>hp (by rw [actualLowFullMask,he,zero_mul])
  have hy : (∏ j∈listedMaskDescriptors A q N a t,F.mask i (j,(leafY p.2).val.take j.1) pole (w p))≠0 :=
    fun he=>hp (by rw [actualLowFullMask,he,mul_zero])
  exact ⟨F.value_support i _ pole _ (fun hz=>hx (Finset.prod_eq_zero hd' hz)),
    F.value_support i _ pole _ (fun hz=>hy (Finset.prod_eq_zero hd' hz))⟩
/-- The original canonical finest leaf fibres are measurable actual
half-open cube fibres, not arbitrary selected labels. -/
theorem suffixParentLeaf_fibre_measurable {d N : ℕ}
    (b : OrthonormalBasis (Fin d) ℝ E) (o : E) (C : FrostmanCube d) (P : List (Fin d→Bool))
    (l : FrostmanCube.GridLeaf d N) :
    MeasurableSet {x : SuffixParent b o C P | suffixParentLeaf b o C P N x=l} := by
  have he : {x : SuffixParent b o C P | suffixParentLeaf b o C P N x=l} =
      (Subtype.val : SuffixParent b o C P→E) ⁻¹' suffixPhysicalCube b o (C.descend l.val) := by
    ext x
    constructor
    · intro hx
      change suffixParentLeaf b o C P N x=l at hx
      exact hx ▸ suffixParentLeaf_mem b o C P N x
    · intro hx
      apply Subtype.ext
      exact C.descend_eq_of_mem _ _ (by rw [(suffixParentLeaf b o C P N x).property,l.property])
        (suffixParentLeaf_mem b o C P N x) hx
  rw [he]
  exact (suffixPhysicalCube_measurable b o _).preimage measurable_subtype_coe
end
end Falconer
