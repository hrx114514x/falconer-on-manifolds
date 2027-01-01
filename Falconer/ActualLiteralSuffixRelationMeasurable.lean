import Falconer.ActualLowFullMask
import Falconer.ActualLiteralNamedCarrier
import Falconer.ActualSuffixCanonicalGrid
import Falconer.ActualSuffixTestMeasurability
open Set MeasureTheory
namespace Falconer
noncomputable section
variable {E:Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {d N:ℕ}

/-- The exact positive state uses a Borel original full tested
relation at every level and frequency, with the canonical finest
leaf lookup and the same actual sphere direction. -/
theorem actualLiteral_suffix_relation_measurable
    (ctx:ActualLiteralNamedContext E d N) (hw:Measurable ctx.direction)
    (hgood:∀ i j,MeasurableSet (ctx.tests.good i j))
    (a t i:ℕ) (P Q:List (Fin d→Bool)) :
    MeasurableSet (actualSuffixTestRelation ctx.profile ctx.q a t i ctx.tests
      (suffixParentLeaf ctx.basis ctx.origin ctx.cube P N) (suffixParentLeaf ctx.basis ctx.origin ctx.cube Q N)
      (ctx.directionOn P Q)) := by
  apply actualSuffixTestRelation_measurable
  · exact hw.comp (measurable_subtype_coe.prodMap measurable_subtype_coe)
  · intro desc hd z
    have hp:desc.1≤N := by
      obtain ⟨b,u,hb,hu,ho,_⟩ := (mem_listedMaskDescriptors_iff ctx.profile ctx.q N a t desc).mp hd
      exact ho.2.1.1
    exact suffixDepthPrefix_fibre_measurable ctx.basis ctx.origin ctx.cube (Subtype.val:SuffixParent ctx.basis ctx.origin ctx.cube P→E)
      measurable_subtype_coe (suffixParentLeaf ctx.basis ctx.origin ctx.cube P N)
      (suffixParentLeaf_mem ctx.basis ctx.origin ctx.cube P N) desc.1 hp z
  · intro desc hd z
    have hp:desc.1≤N := by
      obtain ⟨b,u,hb,hu,ho,_⟩ := (mem_listedMaskDescriptors_iff ctx.profile ctx.q N a t desc).mp hd
      exact ho.2.1.1
    exact suffixDepthPrefix_fibre_measurable ctx.basis ctx.origin ctx.cube (Subtype.val:SuffixParent ctx.basis ctx.origin ctx.cube Q→E)
      measurable_subtype_coe (suffixParentLeaf ctx.basis ctx.origin ctx.cube Q N)
      (suffixParentLeaf_mem ctx.basis ctx.origin ctx.cube Q N) desc.1 hp z
  · intro desc hd z
    exact hgood i (desc,z)
end
end Falconer
