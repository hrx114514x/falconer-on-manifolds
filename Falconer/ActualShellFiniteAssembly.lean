import Falconer.SeparatedAngularL2

/-! A finite list of angular differential terms is combined only after
the weighted frequency-average bound. The residual is paid exactly once.
This wrapper allows a fixed finite or polynomially sized derivative list. -/
open Set MeasureTheory
open scoped ENNReal BigOperators
namespace Falconer

variable {ι R : Type*} [MeasurableSpace R]

theorem enorm_sum_sq_le_card {s : Finset ι} (f : ι → ℂ) :
    ‖∑ i ∈ s, f i‖ₑ^2 ≤ (s.card : ℝ≥0∞) * ∑ i ∈ s, ‖f i‖ₑ^2 := by
  have h : ‖∑ i ∈ s, f i‖^2 ≤ (s.card : ℝ) * ∑ i ∈ s, ‖f i‖^2 := by
    calc
      _ ≤ (∑ i ∈ s, ‖f i‖)^2 :=
        pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2
      _ ≤ _ := by
        have H := Finset.sum_mul_sq_le_sq_mul_sq s (fun i => ‖f i‖) (fun _ => (1:ℝ))
        simpa [mul_comm] using H
  have H := ENNReal.ofReal_le_ofReal h
  rw [ENNReal.ofReal_mul (Nat.cast_nonneg _),ENNReal.ofReal_natCast,
    ENNReal.ofReal_sum_of_nonneg (fun i _ => sq_nonneg _)] at H
  simp_rw [ENNReal.ofReal_pow (norm_nonneg _),ofReal_norm_eq_enorm] at H
  exact H

theorem enorm_add_sq_le_two (x y : ℂ) :
    ‖x+y‖ₑ^2 ≤ 2*(‖x‖ₑ^2+‖y‖ₑ^2) := by
  have h : ‖x+y‖^2 ≤ 2*(‖x‖^2+‖y‖^2) := by
    have h' := pow_le_pow_left₀ (norm_nonneg (x+y)) (norm_add_le x y) 2
    nlinarith [sq_nonneg (‖x‖-‖y‖)]
  have H := ENNReal.ofReal_le_ofReal h
  rw [ENNReal.ofReal_mul (by norm_num),ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _)] at H
  simp_rw [ENNReal.ofReal_pow (norm_nonneg _),ofReal_norm_eq_enorm] at H
  simpa using H

/-- Finite recombination of the actual radial terms plus a single
residual. The radial weight belongs to the measure, not the endpoint
factors; all coefficient-frequency integrals have already been paid
by the positive finite dominating measure. -/
theorem shell_finite_energy_assembly (μ : Measure R)
    (s : Finset ι) (F E : R → ℂ) (T : ι → R → ℂ)
    (hT : ∀ i ∈ s, Measurable (T i)) (hE : Measurable E)
    (heq : ∀ r, F r = (∑ i ∈ s, T i r) + E r)
    (H : ℝ≥0∞) (err : ℝ≥0∞)
    (hH : ∀ i ∈ s, (∫⁻ r, ‖T i r‖ₑ^2 ∂μ) ≤ H)
    (herr : (∫⁻ r, ‖E r‖ₑ^2 ∂μ) ≤ err) :
    (∫⁻ r, ‖F r‖ₑ^2 ∂μ) ≤ 2*((s.card : ℝ≥0∞)^2*H+err) := by
  have hpoint (r : R) : ‖F r‖ₑ^2 ≤
      2*((s.card : ℝ≥0∞)*∑ i ∈ s, ‖T i r‖ₑ^2 + ‖E r‖ₑ^2) := by
    rw [heq]
    exact (enorm_add_sq_le_two _ _).trans (mul_le_mul_left' (add_le_add_right
      (enorm_sum_sq_le_card (s := s) (fun i => T i r)) _) _)
  refine (lintegral_mono hpoint).trans ?_
  have hmeas : Measurable (fun r => (s.card : ℝ≥0∞)*∑ i ∈ s, ‖T i r‖ₑ^2) :=
    measurable_const.mul (Finset.measurable_sum _ fun i hi => (hT i hi).enorm.pow_const _)
  rw [lintegral_const_mul' _ _ (by simp),
    lintegral_add_left hmeas,lintegral_const_mul' _ _ (by simp),
    lintegral_finset_sum s (fun i hi => (hT i hi).enorm.pow_const _)]
  apply mul_le_mul_left'
  apply add_le_add _ herr
  calc
    _ ≤ (s.card:ℝ≥0∞)*(∑ i ∈ s, H) :=
      mul_le_mul_left' (Finset.sum_le_sum hH) _
    _ = _ := by simp [nsmul_eq_mul,pow_two,mul_assoc]

end Falconer
