import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Prod

/-! A scalar L² bound for averaging a separated family with a finite
frequency measure (which can include the integrable Fourier weight). -/

open MeasureTheory
open scoped ENNReal

namespace Falconer

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]

theorem lintegral_sq_le_mass_mul (ν : Measure β)
    (f : β → ℝ≥0∞) (hf : AEMeasurable f ν) :
    (∫⁻ k, f k ∂ν) ^ 2 ≤ ν Set.univ * (∫⁻ k, f k ^ 2 ∂ν) := by
  have hh := ENNReal.lintegral_mul_le_Lp_mul_Lq ν Real.HolderConjugate.two_two
    (f := f) (g := fun _ => (1 : ℝ≥0∞)) hf aemeasurable_const
  have hs := ENNReal.rpow_le_rpow hh (by norm_num : 0 ≤ (2 : ℝ))
  simp only [Pi.mul_apply, mul_one, ENNReal.one_rpow, lintegral_const] at hs
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_mul,
    ← ENNReal.rpow_mul] at hs
  have hhalf : (1 / (2 : ℝ)) * 2 = 1 := by norm_num
  simp only [hhalf, ENNReal.rpow_one] at hs
  have hrpow (x : ℝ≥0∞) : x ^ (2 : ℝ) = x ^ (2 : ℕ) := by
    simpa only [Nat.cast_ofNat] using ENNReal.rpow_natCast x 2
  simpa only [hrpow, one_mul, mul_comm] using hs

/-- If the individual (radial) squared norms are bounded by a common
quantity, averaging over a finite frequency measure costs only its mass. -/
theorem separated_shell_l2_bound
    (μ : Measure α) [SFinite μ] (ν : Measure β) [IsFiniteMeasure ν]
    (T : α × β → ℂ) (hT : Measurable T) (C : ℝ≥0∞)
    (hC : ∀ k, (∫⁻ r, ‖T (r,k)‖ₑ ^ 2 ∂μ) ≤ C) :
    (∫⁻ r, ‖∫ k, T (r,k) ∂ν‖ₑ ^ 2 ∂μ) ≤ (ν Set.univ) ^ 2 * C := by
  let M := ν Set.univ
  have hf : Measurable (fun p : α × β => ‖T p‖ₑ ^ 2) := hT.enorm.pow_const _
  have hm : M ≠ ∞ := measure_ne_top ν _
  calc
    _ ≤ ∫⁻ r, ∫⁻ k, M * ‖T (r,k)‖ₑ ^ 2 ∂ν ∂μ := by
      apply lintegral_mono
      intro r
      change ‖∫ k, T (r,k) ∂ν‖ₑ ^ 2 ≤ ∫⁻ k, M * ‖T (r,k)‖ₑ ^ 2 ∂ν
      rw [lintegral_const_mul' _ _ hm]
      exact (pow_le_pow_left' (enorm_integral_le_lintegral_enorm _) 2).trans
        (lintegral_sq_le_mass_mul ν _
          (hT.enorm.comp (measurable_const.prodMk measurable_id)).aemeasurable)
    _ = ∫⁻ k, ∫⁻ r, M * ‖T (r,k)‖ₑ ^ 2 ∂μ ∂ν :=
      lintegral_lintegral_swap (f := fun r k => M * ‖T (r,k)‖ₑ ^ 2)
        ((measurable_const.mul hf).aemeasurable)
    _ ≤ ∫⁻ _ : β, M * C ∂ν := by
      apply lintegral_mono
      intro k
      change (∫⁻ r, M * ‖T (r,k)‖ₑ ^ 2 ∂μ) ≤ M * C
      rw [lintegral_const_mul' _ _ hm]
      exact mul_le_mul_left' (hC k) M
    _ = (ν Set.univ) ^ 2 * C := by
      rw [lintegral_const]
      simp only [M, pow_two]
      ac_rfl

end Falconer
