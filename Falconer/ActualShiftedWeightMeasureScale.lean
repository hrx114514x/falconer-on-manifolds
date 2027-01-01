import Falconer.ActualShiftedPhysicalMaskScale
open Set MeasureTheory Filter
open scoped ENNReal
namespace Falconer
noncomputable section
theorem actual_shifted_weight_measure_scale {X:Type*} [MeasurableSpace X]
    (m:Measure X) (D:X→ℝ) (hD:Measurable D) (hpos:∀ᵐ p ∂m,0≤D p) (n:ℝ) :
    m.withDensity (fun p=>ENNReal.ofReal ((shiftedPhysicalDistance D p)^(-n/2)))=
      ENNReal.ofReal ((2*Real.pi)⁻¹^(-n/2)) • m.withDensity (fun p=>ENNReal.ofReal ((D p)^(-n/2))) := by
  rw [←withDensity_smul _ (hD.pow_const _).ennreal_ofReal]
  apply withDensity_congr_ae
  filter_upwards [hpos] with p hp
  change ENNReal.ofReal (((2*Real.pi)⁻¹*D p)^(-n/2))=
    ENNReal.ofReal ((2*Real.pi)⁻¹^(-n/2))*ENNReal.ofReal ((D p)^(-n/2))
  rw [Real.mul_rpow (by positivity) hp,ENNReal.ofReal_mul (by positivity)]
end
end Falconer
