import Falconer.ActualSuffixMeasuredState

open Set MeasureTheory
open scoped ENNReal BigOperators
namespace Falconer
noncomputable section

/-- Disjoint witnessed original rectangles give an exact measure sandwich.
No replacement of the original product measure by atoms or model weights. -/
theorem suffix_original_product_sandwich
    {X Y I : Type*} [MeasurableSpace X] [MeasurableSpace Y] [Fintype I]
    (μ : Measure X) (ν : Measure Y) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (D : X × Y → ℝ) (hD : Measurable D)
    (A : I → Set X) (B : I → Set Y)
    (hA : ∀i, MeasurableSet (A i)) (hB : ∀i, MeasurableSet (B i))
    (hd : Pairwise (Function.onFun Disjoint (fun i => A i ×ˢ B i)))
    (G H : Set (X × Y))
    (hG : G ⊆ ⋃i, A i ×ˢ B i)
    (hH : (⋃i, A i ×ˢ B i) ⊆ H) :
    ((μ.prod ν).restrict G).map D ≤
      Measure.sum (fun i => ((μ.restrict (A i)).prod (ν.restrict (B i))).map D) ∧
    Measure.sum (fun i => ((μ.restrict (A i)).prod (ν.restrict (B i))).map D) ≤
      ((μ.prod ν).restrict H).map D := by
  have he : ((μ.prod ν).restrict (⋃i, A i ×ˢ B i)).map D =
      Measure.sum (fun i => ((μ.restrict (A i)).prod (ν.restrict (B i))).map D) := by
    rw [Measure.restrict_iUnion hd (fun i => (hA i).prod (hB i)),
      Measure.map_sum hD.aemeasurable]
    congr 1
    funext i
    rw [Measure.prod_restrict]
  rw [← he]
  exact ⟨Measure.map_mono (Measure.restrict_mono hG le_rfl) hD,
    Measure.map_mono (Measure.restrict_mono hH le_rfl) hD⟩

end
end Falconer
