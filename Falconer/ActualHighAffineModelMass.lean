import Falconer.ActualNamedShellCoordinate
import Falconer.ActualBModelScalePacket
open Set MeasureTheory
open scoped ENNReal
namespace Falconer
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The actual high affine coordinate law has exactly the original
parent real mass divided by its model mass. -/
theorem shellModelMeasure_map_real_univ (ρ : Measure E) (F : E≃ᵐ E)
    (X : Set E) {M:ℝ} (hM:0<M) :
    (shellModelMeasure (ρ.map F) (F '' X) M).real univ=ρ.real X/M := by
  rw [←shellModelMeasure_map_equiv,Measure.real_def,Measure.map_apply F.measurable MeasurableSet.univ]
  rw [Set.preimage_univ,shellModelMeasure,Measure.smul_apply,smul_eq_mul,Measure.restrict_apply_univ,
    ENNReal.toReal_mul,ENNReal.toReal_ofReal (inv_nonneg.mpr hM.le),div_eq_mul_inv,Measure.real_def,mul_comm]

end
end Falconer
