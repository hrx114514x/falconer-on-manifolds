import Falconer.ActualShellPositiveLaw
import Falconer.SmoothPatchActualBesov
open Set MeasureTheory Filter
open scoped ENNReal RealInnerProductSpace
namespace Falconer
noncomputable section
/-- In the charged full-rectangle case the target is not truncated
by the exceptional direction deletion. It is exactly the physical
positive shell target with unit amplitude and normalization P=1. -/
theorem smoothPatch_fullRectangle_shellLaw
    {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (A : Set X) (B : Set Y) (hμ : μ Aᶜ = 0) (hν : ν Bᶜ = 0)
    (D : X×Y → ℝ) (n : ℕ) :
    (((μ.prod ν).restrict (A ×ˢ B)).withDensity (fun p => ENNReal.ofReal ((D p)^(-(n:ℝ)/2)))).map D =
    shellPositiveDistanceLaw μ ν D (fun _ => 1) n 1 1 1 := by
  have hr : (μ.prod ν).restrict (A ×ˢ B) = μ.prod ν :=
    Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr (Measure.measure_prod_compl_eq_zero hμ hν))
  rw [hr,shellPositiveDistanceLaw]
  simp
/-- Exact physical-to-Mathlib Fourier frequency convention for the
same positive measure. -/
theorem smoothPatch_physical_fourier
    (μ : Measure ℝ) (r : ℝ) :
    spatialMeasureFourier μ r = ∫ y, realPhaseExp (-2*Real.pi*r) y ∂μ := by
  unfold spatialMeasureFourier
  apply integral_congr_ae
  filter_upwards [] with y
  unfold spatialFourierChar realPhaseExp
  rw [RCLike.inner_apply]
  simp [mul_assoc]
/-- Exact weighted original full product Fourier transform at the
physical angular frequency, with neither G_N deletion nor a chosen
new approximation. -/
theorem smoothPatch_fullRectangle_shellFourier
    {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (A : Set X) (B : Set Y) (hμ : μ Aᶜ = 0) (hν : ν Bᶜ = 0)
    (D : X×Y → ℝ) (hD : Measurable D) (hDpos : ∀ᵐ p ∂μ.prod ν, 0≤D p)
    (n : ℕ) (r : ℝ) :
    spatialMeasureFourier
      ((((μ.prod ν).restrict (A ×ˢ B)).withDensity (fun p => ENNReal.ofReal ((D p)^(-(n:ℝ)/2)))).map D) r =
    shellPhysicalTargetAggregate μ ν D (fun _ => 1) n 1 (-2*Real.pi*r) := by
  rw [smoothPatch_fullRectangle_shellLaw μ ν A B hμ hν D n, smoothPatch_physical_fourier]
  have h : ∀ᵐ p ∂μ.prod ν, 0≤D p ∧ 0≤(1:ℝ) := hDpos.mono (fun p hp => ⟨hp,zero_le_one⟩)
  simpa using shellPositiveDistanceLaw_transform μ ν D (fun _ => (1:ℝ)) hD measurable_const n
    (P := 1) (M₁ := 1) (M₂ := 1) zero_lt_one zero_lt_one zero_lt_one h (-2*Real.pi*r)
end
end Falconer
