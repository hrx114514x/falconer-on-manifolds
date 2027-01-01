import Falconer.ActualLiteralNamedFullSupport
open Set Metric MeasureTheory Filter
open scoped ENNReal BigOperators ContDiff ComplexConjugate InnerProductSpace
namespace Falconer
noncomputable section
open Classical
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {d N : ℕ}
theorem actualLiteralRawFar_support_relation_signed
    (ctx : ActualLiteralNamedContext E d N) (P Q : List (Fin d→Bool))
    (a₀ t₀ a b v i : ℕ) (hq : 0<ctx.q) (ha₀ : a₀≤a) (hab : a<b) (hvt : v≤t₀)
    (m₁ m₂ : E→ℂ)
    (xy : SuffixParent ctx.basis ctx.origin ctx.cube P×SuffixParent ctx.basis ctx.origin ctx.cube Q) :
    let amp := fun w : E=>ctx.angularSymbol a₀ t₀ a i m₁ (xy.1,w)*conj (ctx.angularSymbol a₀ t₀ a i m₂ (xy.2,w))
    (ctx.directionOn P Q xy:E)∈tsupport amp ∨ (-ctx.directionOn P Q xy:E)∈tsupport amp →
      xy∈actualSuffixTestRelation ctx.profile ctx.q b v (i+1) ctx.tests
        (suffixParentLeaf ctx.basis ctx.origin ctx.cube P N)
        (suffixParentLeaf ctx.basis ctx.origin ctx.cube Q N) (ctx.directionOn P Q) := by
  dsimp only
  let F := ctx.tests
  let anchor := bCanonicalAmbientAnchor ctx.basis ctx.origin ctx.cube N
  let amp := fun w : E=>ctx.angularSymbol a₀ t₀ a i m₁ (xy.1,w)*conj (ctx.angularSymbol a₀ t₀ a i m₂ (xy.2,w))
  have H (θ : DirectionSphere E) (h : (θ:E)∈tsupport amp) :
      ∀ desc∈listedMaskDescriptors ctx.profile ctx.q N b v,
      (θ∈F.good (i+1) (desc,(suffixParentLeaf ctx.basis ctx.origin ctx.cube P N xy.1).val.take desc.1) ∧
        -θ∈F.good (i+1) (desc,(suffixParentLeaf ctx.basis ctx.origin ctx.cube P N xy.1).val.take desc.1)) ∧
      (θ∈F.good (i+1) (desc,(suffixParentLeaf ctx.basis ctx.origin ctx.cube Q N xy.2).val.take desc.1) ∧
        -θ∈F.good (i+1) (desc,(suffixParentLeaf ctx.basis ctx.origin ctx.cube Q N xy.2).val.take desc.1)) := by
    have hx : (θ:E)∈tsupport (fun w=>ctx.angularSymbol a₀ t₀ a i m₁ (xy.1,w)) := tsupport_mul_subset_left h
    have hy : (θ:E)∈tsupport (fun w=>ctx.angularSymbol a₀ t₀ a i m₂ (xy.2,w)) := by
      rw [←far_tsupport_conj]
      exact tsupport_mul_subset_right h
    intro desc hd
    have hs := actualNamedFar_child_descriptors_active ctx.profile hq ha₀ hab hvt hd
    have hx' := anchoredAngularSymbol_tsupport_tests (ctx.tests.toBAnchor N) i (actualNamedActiveDescriptors ctx.profile ctx.q N a₀ t₀ a) ctx.pole θ anchor m₁ xy.1 hx desc hs
    have hy' := anchoredAngularSymbol_tsupport_tests (ctx.tests.toBAnchor N) i (actualNamedActiveDescriptors ctx.profile ctx.q N a₀ t₀ a) ctx.pole θ anchor m₂ xy.2 hy desc hs
    have hAx : (anchor desc (xy.1:E)).val=(suffixParentLeaf ctx.basis ctx.origin ctx.cube P N xy.1).val.take desc.1 := by
      dsimp [anchor,bCanonicalAmbientAnchor]
      rw [bCanonicalAnchor_val,suffixParentLeaf_eq_ambient]
    have hAy : (anchor desc (xy.2:E)).val=(suffixParentLeaf ctx.basis ctx.origin ctx.cube Q N xy.2).val.take desc.1 := by
      dsimp [anchor,bCanonicalAmbientAnchor]
      rw [bCanonicalAnchor_val,suffixParentLeaf_eq_ambient]
    change θ∈F.good (i+1) (desc,(anchor desc (xy.1:E)).val) ∧
      -θ∈F.good (i+1) (desc,(anchor desc (xy.1:E)).val) at hx'
    change θ∈F.good (i+1) (desc,(anchor desc (xy.2:E)).val) ∧
      -θ∈F.good (i+1) (desc,(anchor desc (xy.2:E)).val) at hy'
    exact ⟨hAx ▸ hx',hAy ▸ hy'⟩
  intro h desc hd
  rcases h with h|h
  · have J := H (ctx.directionOn P Q xy) h desc hd
    exact ⟨J.1.1,J.2.1⟩
  · have J := H (-ctx.directionOn P Q xy) h desc hd
    simpa only [neg_neg] using And.intro J.1.2 J.2.2


end
end Falconer
