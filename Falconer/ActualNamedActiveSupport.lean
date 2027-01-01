import Falconer.ActualNamedFarSupport
import Falconer.ActualNamedDescentFrames

open Set Metric MeasureTheory
open scoped ENNReal BigOperators ComplexConjugate
namespace Falconer
noncomputable section
open Classical
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {d N : ℕ}

/-- Exactly the original descriptor list of the angular frame, with
reached anchors removed. No new descriptor selection occurs. -/
def actualNamedActiveDescriptors (A : ℕ→ℝ) (q N a₀ t₀ a : ℕ) : Finset MaskDescriptor :=
  (listedMaskDescriptors A q N a₀ t₀).filter (fun desc=>a<desc.1)

theorem actualNamedFar_child_descriptors_active (A : ℕ→ℝ) {q N a₀ t₀ a b v : ℕ}
    (hq : 0<q) (ha₀ : a₀≤a) (hab : a<b) (hvt : v≤t₀) :
    listedMaskDescriptors A q N b v ⊆ actualNamedActiveDescriptors A q N a₀ t₀ a := by
  intro desc hd
  apply Finset.mem_filter.mpr
  refine ⟨listedMaskDescriptors_nested A q N (ha₀.trans hab.le) hvt hd,?_⟩
  obtain ⟨c,u,hc,hu,ho,hproj⟩ := (mem_listedMaskDescriptors_iff A q N b v desc).mp hd
  have H := descriptor_origin_span hq ho.1
  omega

/-- Actual active B symbols retain all child D descriptors at either
stationary cap, even after exact reached-block removal. This is the
missing literal support inclusion when current a is greater than a₀. -/
theorem actualNamedFar_active_support_relation_signed
    (b : OrthonormalBasis (Fin d) ℝ E) (o : E) (C : FrostmanCube d)
    (P Q : List (Fin d→Bool)) (A : ℕ→ℝ) (q a₀ t₀ a c v i : ℕ)
    (hq : 0<q) (ha₀ : a₀≤a) (hac : a<c) (hvt : v≤t₀)
    (F : FullAnchorTests (SuffixAnchorIndex d) E)
    (w₀ : DirectionSphere E) (m₁ m₂ : E→ℂ)
    (w : SuffixParent b o C P×SuffixParent b o C Q→DirectionSphere E)
    (xy : SuffixParent b o C P×SuffixParent b o C Q) :
    let s := actualNamedActiveDescriptors A q N a₀ t₀ a
    let amp := fun u : E =>
      anchoredAngularSymbol (F.toBAnchor N) i s w₀ (bCanonicalAmbientAnchor b o C N) m₁ (xy.1,u) *
      conj (anchoredAngularSymbol (F.toBAnchor N) i s w₀ (bCanonicalAmbientAnchor b o C N) m₂ (xy.2,u))
    (w xy:E)∈tsupport amp ∨ (-w xy:E)∈tsupport amp →
      xy∈actualSuffixTestRelation A q c v (i+1) F
        (suffixParentLeaf b o C P N) (suffixParentLeaf b o C Q N) w := by
  dsimp only
  let s := actualNamedActiveDescriptors A q N a₀ t₀ a
  let anchor := bCanonicalAmbientAnchor b o C N
  let amp := fun u : E =>
      anchoredAngularSymbol (F.toBAnchor N) i s w₀ anchor m₁ (xy.1,u) *
      conj (anchoredAngularSymbol (F.toBAnchor N) i s w₀ anchor m₂ (xy.2,u))
  have H (θ : DirectionSphere E) (h : (θ:E)∈tsupport amp) :
      ∀ desc∈listedMaskDescriptors A q N c v,
      (θ∈F.good (i+1) (desc,(suffixParentLeaf b o C P N xy.1).val.take desc.1) ∧
        -θ∈F.good (i+1) (desc,(suffixParentLeaf b o C P N xy.1).val.take desc.1)) ∧
      (θ∈F.good (i+1) (desc,(suffixParentLeaf b o C Q N xy.2).val.take desc.1) ∧
        -θ∈F.good (i+1) (desc,(suffixParentLeaf b o C Q N xy.2).val.take desc.1)) := by
    have hx : (θ:E)∈tsupport (fun u=>anchoredAngularSymbol (F.toBAnchor N) i s w₀ anchor m₁ (xy.1,u)) :=
      tsupport_mul_subset_left h
    have hy : (θ:E)∈tsupport (fun u=>anchoredAngularSymbol (F.toBAnchor N) i s w₀ anchor m₂ (xy.2,u)) := by
      rw [←far_tsupport_conj]
      exact tsupport_mul_subset_right h
    intro desc hd
    have hs := actualNamedFar_child_descriptors_active A hq ha₀ hac hvt hd
    have hx' := anchoredAngularSymbol_tsupport_tests (F.toBAnchor N) i s w₀ θ anchor m₁ xy.1 hx desc hs
    have hy' := anchoredAngularSymbol_tsupport_tests (F.toBAnchor N) i s w₀ θ anchor m₂ xy.2 hy desc hs
    have hAx : (anchor desc (xy.1:E)).val=(suffixParentLeaf b o C P N xy.1).val.take desc.1 := by
      dsimp [anchor,bCanonicalAmbientAnchor]
      rw [bCanonicalAnchor_val,suffixParentLeaf_eq_ambient]
    have hAy : (anchor desc (xy.2:E)).val=(suffixParentLeaf b o C Q N xy.2).val.take desc.1 := by
      dsimp [anchor,bCanonicalAmbientAnchor]
      rw [bCanonicalAnchor_val,suffixParentLeaf_eq_ambient]
    change θ∈F.good (i+1) (desc,(anchor desc (xy.1:E)).val) ∧
      -θ∈F.good (i+1) (desc,(anchor desc (xy.1:E)).val) at hx'
    change θ∈F.good (i+1) (desc,(anchor desc (xy.2:E)).val) ∧
      -θ∈F.good (i+1) (desc,(anchor desc (xy.2:E)).val) at hy'
    exact ⟨hAx ▸ hx',hAy ▸ hy'⟩
  intro h desc hd
  rcases h with h|h
  · have J := H (w xy) h desc hd
    exact ⟨J.1.1,J.2.1⟩
  · have J := H (-w xy) h desc hd
    simpa only [neg_neg] using And.intro J.1.2 J.2.2

end
end Falconer
