import Falconer.ActualPositivePreparedVariableWeightedMask
import Falconer.SmoothPatchPreparedMaskShell
open Set MeasureTheory
open scoped ENNReal
namespace Falconer
theorem actualVariablePreparedMaskShell_constant
    {E : Type*} [MeasurableSpace E]
    (m : Measure (E×E)) (D : E×E→ℝ) (nθ : ℕ) (Γ : Set (E×E))
    (S : ℕ→Set (E×E)) :
    ActualVariablePreparedMaskShell m D nθ (fun _=>Γ) S ↔
    SmoothPatchPreparedMaskShell ((m.restrict Γ).withDensity
      (fun p=>ENNReal.ofReal ((D p)^(-(nθ:ℝ)/2)))) D S := Iff.rfl
end Falconer
