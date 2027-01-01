import Falconer.CompactParametricIntegral
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! Angular smoothing against a restricted measure: smoothness comes
from the kernel alone. A derivative may be integrated only over its
own cap before dividing by the mass normalizer. -/
open Set MeasureTheory Metric
open scoped ContDiff ENNReal
namespace Falconer
noncomputable section
universe u
variable {E P W : Type u}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [SecondCountableTopology E]
  [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [ProperSpace P]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
  {μ : Measure E} [IsLocallyFiniteMeasure μ]
  {K U : Set E} {f : P → E → W}

theorem restrictedMask_contDiff (hK : IsCompact K) (j : ℕ)
    (hf : ContDiff ℝ j (Function.uncurry f)) (D : ℝ) :
    ContDiff ℝ j (fun p => D⁻¹ • ∫ x in K, f p x ∂μ.restrict U) := by
  letI : IsLocallyFiniteMeasure (μ.restrict U) := Measure.isLocallyFiniteMeasure_of_le Measure.restrict_le_self
  exact contDiff_const.smul (contDiff_compactIntegral (ν := μ.restrict U) hK j hf)

/-- Integrate the j-th derivative with the restricted measure. The
neighborhood indicator is not differentiated. -/
theorem restrictedMask_deriv (hK : IsCompact K) (j : ℕ)
    (hf : ContDiff ℝ j (Function.uncurry f)) (D : ℝ) (q : P) :
    iteratedFDeriv ℝ j (fun p => D⁻¹ • ∫ x in K, f p x ∂μ.restrict U) q =
      D⁻¹ • ∫ x in K, iteratedFDeriv ℝ j (fun p => f p x) q ∂μ.restrict U := by
  letI : IsLocallyFiniteMeasure (μ.restrict U) := Measure.isLocallyFiniteMeasure_of_le Measure.restrict_le_self
  rw [iteratedFDeriv_const_smul_apply'
    (contDiff_compactIntegral (ν := μ.restrict U) hK j hf).contDiffAt]
  rw [iteratedFDeriv_compactIntegral (ν := μ.restrict U) hK j hf]

/-- An upper bound using the measure of the derivative support, not
the whole sphere. S need not be compact, the outer domain is. -/
theorem restrictedMask_deriv_local_norm_le
    (hK : IsCompact K) (j : ℕ)
    (hf : ContDiff ℝ j (Function.uncurry f)) (q : P)
    (S : Set E) (hS : S ⊆ K) (C D : ℝ) (hC : 0 ≤ C) (hD : 0 < D)
    (hzero : ∀ x ∈ K \ S, iteratedFDeriv ℝ j (fun p => f p x) q = 0)
    (hb : ∀ x ∈ S, ‖iteratedFDeriv ℝ j (fun p => f p x) q‖ ≤ C) :
    ‖iteratedFDeriv ℝ j (fun p => D⁻¹ • ∫ x in K, f p x ∂μ.restrict U) q‖ ≤
      C * (μ S).toReal / D := by
  rw [restrictedMask_deriv hK j hf D q]
  apply (ContinuousMultilinearMap.opNorm_smul_le _ _).trans
  rw [Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hD.le)]
  have hEq := setIntegral_eq_of_subset_of_forall_diff_eq_zero
      (μ := μ.restrict U) (f := fun x => iteratedFDeriv ℝ j (fun p => f p x) q)
      hK.measurableSet hS hzero
  rw [hEq]
  have hfin : μ S < ⊤ := (measure_mono hS).trans_lt hK.measure_lt_top
  have hle : (μ.restrict U) S ≤ μ S := Measure.restrict_le_self S
  have hb' := norm_setIntegral_le_of_norm_le_const
    (μ := μ.restrict U) (hle.trans_lt hfin) hb
  calc
    _ ≤ D⁻¹ * (C * ((μ.restrict U) S).toReal) :=
      mul_le_mul_of_nonneg_left hb' (inv_nonneg.mpr hD.le)
    _ ≤ D⁻¹ * (C * (μ S).toReal) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (ENNReal.toReal_mono hfin.ne hle) hC) (inv_nonneg.mpr hD.le)
    _ = _ := by ring

/-- If cap mass and normalizing mass have a constant ratio, the
normalized derivative loses only the stated inverse-radius power. -/
theorem restrictedMask_deriv_scale
    (hK : IsCompact K) (j : ℕ)
    (hf : ContDiff ℝ j (Function.uncurry f)) (q : P)
    (S : Set E) (hS : S ⊆ K) (A D r V C : ℝ)
    (hA : 0 ≤ A) (hD : 0 < D) (hr : 0 < r) (hC : 0 ≤ C)
    (hV : (μ S).toReal ≤ V) (hRatio : V ≤ C * D)
    (hzero : ∀ x ∈ K \ S, iteratedFDeriv ℝ j (fun p => f p x) q = 0)
    (hb : ∀ x ∈ S, ‖iteratedFDeriv ℝ j (fun p => f p x) q‖ ≤ A * r⁻¹ ^ j) :
    ‖iteratedFDeriv ℝ j (fun p => D⁻¹ • ∫ x in K, f p x ∂μ.restrict U) q‖ ≤
      A * C * r⁻¹ ^ j := by
  apply (restrictedMask_deriv_local_norm_le hK j hf q S hS _ D
    (mul_nonneg hA (pow_nonneg (inv_nonneg.mpr hr.le) _)) hD hzero hb).trans
  apply (div_le_iff₀ hD).mpr
  calc
    A * r⁻¹^j * (μ S).toReal ≤ A * r⁻¹^j * (C*D) :=
      mul_le_mul_of_nonneg_left (hV.trans hRatio) (by positivity)
    _ = A*C*r⁻¹^j*D := by ring

end
end Falconer
