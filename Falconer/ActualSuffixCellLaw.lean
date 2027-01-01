import Falconer.ActualFarSpatialPairSwap
import Falconer.ActualSuffixPhysicalCellCollision

open Set MeasureTheory
open scoped ENNReal
namespace Falconer
noncomputable section
open TranslatedBinCollision

/-- The local source law on two original cell subtypes pushes
exactly to the restricted original product law. -/
theorem suffix_cell_law_eq
    {E : Type*} [MeasurableSpace E]
    (μ ν : Measure E) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (X Y : Set E) (hX : MeasurableSet X) (hY : MeasurableSet Y)
    (D : E×E → ℝ) (hD : Measurable D) :
    ((μ.restrict X).prod (ν.restrict Y)).map D =
      ((μ.comap ((↑) : X → E)).prod (ν.comap ((↑) : Y → E))).map
        (fun q : X×Y => D (q.1,q.2)) := by
  rw [← map_comap_subtype_coe hX μ, ← map_comap_subtype_coe hY ν,
    Measure.map_prod_map _ _ measurable_subtype_coe measurable_subtype_coe,
    Measure.map_map hD (measurable_subtype_coe.prodMap measurable_subtype_coe)]
  rfl

/-- Exact same original four endpoint product collision after regrouping. -/
theorem suffix_cell_law_collision_eq
    {E : Type*} [MeasurableSpace E]
    (μ ν : Measure E) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (X Y : Set E) (hX : MeasurableSet X) (hY : MeasurableSet Y)
    (D : E×E → ℝ) (hD : Measurable D) (e c : ℝ) :
    let law := ((μ.restrict X).prod (ν.restrict Y)).map D
    (law.prod law) (collision e c 0) =
      (((μ.comap ((↑):X→E)).prod (μ.comap ((↑):X→E))).prod
        ((ν.comap ((↑):Y→E)).prod (ν.comap ((↑):Y→E))))
      {q : (X×X)×(Y×Y) | |D (q.1.1,q.2.1)-D (q.1.2,q.2.2)|≤c*e} := by
  dsimp only
  rw [suffix_cell_law_eq μ ν X Y hX hY D hD]
  let μ' := μ.comap ((↑):X→E)
  let ν' := ν.comap ((↑):Y→E)
  let D' := fun q : X×Y => D (q.1,q.2)
  have hD' : Measurable D' := hD.comp (measurable_subtype_coe.prodMap measurable_subtype_coe)
  rw [Measure.map_prod_map _ _ hD' hD',Measure.map_apply (hD'.prodMap hD') (measurableSet_collision ..)]
  have HP := farQuadSwap_measurePreserving μ' μ' ν' ν'
  have hm : MeasurableSet (Prod.map D' D' ⁻¹' collision e c 0) :=
    (hD'.prodMap hD') (measurableSet_collision ..)
  rw [← HP.map_eq,Measure.map_apply HP.measurable hm]
  congr 1
  ext q
  simp [farQuadSwap_apply,collision,D']
end
end Falconer
