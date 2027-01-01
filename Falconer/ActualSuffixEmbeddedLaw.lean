import Falconer.ActualSuffixProjectionTest

open Set MeasureTheory
namespace Falconer
noncomputable section

/-- Restricting an original source law and then embedding its cell
is exactly restricting the embedded original source law to that cell. -/
theorem suffix_map_restrict_image
    {X E : Type*} [MeasurableSpace X] [MeasurableSpace E]
    (μ : Measure X) {f : X→E} (hf : MeasurableEmbedding f) (S : Set X) (hS : MeasurableSet S) :
    (μ.restrict S).map f = (μ.map f).restrict (f '' S) := by
  ext A hA
  rw [hf.map_apply,Measure.restrict_apply (hf.measurable hA),
    Measure.restrict_apply hA,hf.map_apply,preimage_inter,preimage_image_eq _ hf.injective]

/-- The actual original restricted pair law on arbitrary embedded parent
cells is exactly the ambient original restricted pair law. -/
theorem suffix_embedded_cell_law
    {X Y E : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace E]
    (μ : Measure X) (ν : Measure Y) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {f : X→E} {g : Y→E} (hf : MeasurableEmbedding f) (hg : MeasurableEmbedding g)
    (S : Set X) (T : Set Y) (hS : MeasurableSet S) (hT : MeasurableSet T)
    (D : E×E→ℝ) (hD : Measurable D) :
    ((μ.restrict S).prod (ν.restrict T)).map (fun xy : X×Y => D (f xy.1,g xy.2)) =
      (((μ.map f).restrict (f '' S)).prod ((ν.map g).restrict (g '' T))).map D := by
  rw [← suffix_map_restrict_image μ hf S hS,← suffix_map_restrict_image ν hg T hT,
    Measure.map_prod_map _ _ hf.measurable hg.measurable,
    Measure.map_map hD (hf.measurable.prodMap hg.measurable)]
  rfl
end
end Falconer
