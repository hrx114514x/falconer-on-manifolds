import Falconer.ActualSuffixNamedState
import Falconer.ActualSuffixTestMeasurability

open Set MeasureTheory
open scoped ENNReal
namespace Falconer
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The exact original ambient embedding of a tested parent pair law.
The same original class product measure restricted to the embedded
test set yields the named law, without changing the source law. -/
theorem suffix_namedD_law_ambient
    (ρ : Measure E) [IsFiniteMeasure ρ] (P Q : Set E)
    (hP : MeasurableSet P) (hQ : MeasurableSet Q) (G : Set (P×Q)) (hG : MeasurableSet G)
    (D : E×E→ℝ) (hD : Measurable D) :
    let μ := ρ.comap ((↑):P→E)
    let ν := ρ.comap ((↑):Q→E)
    let f := Prod.map ((↑):P→E) ((↑):Q→E)
    ((μ.prod ν).restrict G).map (fun xy => D (xy.1,xy.2)) =
      ((ρ.prod ρ).restrict (f '' G)).map D := by
  dsimp only
  let μ := ρ.comap ((↑):P→E)
  let ν := ρ.comap ((↑):Q→E)
  let f := Prod.map ((↑):P→E) ((↑):Q→E)
  have hf : MeasurableEmbedding f := (MeasurableEmbedding.subtype_coe hP).prodMap
    (MeasurableEmbedding.subtype_coe hQ)
  change ((μ.prod ν).restrict G).map (D∘f) = ((ρ.prod ρ).restrict (f '' G)).map D
  rw [← Measure.map_map hD hf.measurable,suffix_map_restrict_image _ hf _ hG]
  have hmap : (μ.prod ν).map f = (ρ.restrict P).prod (ρ.restrict Q) := by
    rw [← Measure.map_prod_map _ _ measurable_subtype_coe measurable_subtype_coe]
    exact congrArg₂ Measure.prod (map_comap_subtype_coe hP ρ) (map_comap_subtype_coe hQ ρ)
  rw [hmap,Measure.prod_restrict,Measure.restrict_restrict (hf.measurableSet_image.mpr hG)]
  have hsub : f '' G ⊆ P×ˢQ := by
    rintro _ ⟨xy,hxy,rfl⟩
    exact ⟨xy.1.property,xy.2.property⟩
  rw [Set.inter_eq_left.mpr hsub]
end
end Falconer
