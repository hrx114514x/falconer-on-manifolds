import Falconer.SeparatedShellL2
import Mathlib.MeasureTheory.Integral.Prod

/-! The common-angle pairing is controlled by independent-angle energies.
Measurable coefficients can be bounded without differentiating the masks. -/

open MeasureTheory
open scoped ENNReal

namespace Falconer

variable {Ω R K : Type*} [MeasurableSpace Ω] [MeasurableSpace R] [MeasurableSpace K]

theorem common_angle_sq_le_independent (σ : Measure Ω) (q U V : Ω → ℂ)
    (hU : Measurable U) (hV : Measurable V) (B : ℝ≥0∞) (hB : B ≠ ∞)
    (hq : ∀ ω, ‖q ω‖ₑ ≤ B) :
    ‖∫ ω, q ω * U ω * star (V ω) ∂σ‖ₑ ^ 2 ≤
      B ^ 2 * ((∫⁻ ω, ‖U ω‖ₑ ^ 2 ∂σ) * (∫⁻ ω, ‖V ω‖ₑ ^ 2 ∂σ)) := by
  have hp : (∫⁻ ω, ‖U ω‖ₑ * ‖V ω‖ₑ ∂σ) ^ (2 : ℕ) ≤
      (∫⁻ ω, ‖U ω‖ₑ ^ 2 ∂σ) * (∫⁻ ω, ‖V ω‖ₑ ^ 2 ∂σ) := by
    have hh := ENNReal.lintegral_mul_le_Lp_mul_Lq σ Real.HolderConjugate.two_two
      (f := fun ω => ‖U ω‖ₑ) (g := fun ω => ‖V ω‖ₑ)
      hU.enorm.aemeasurable hV.enorm.aemeasurable
    have hs := ENNReal.rpow_le_rpow hh (by norm_num : 0 ≤ (2 : ℝ))
    simp only [Pi.mul_apply] at hs
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_mul,
      ← ENNReal.rpow_mul] at hs
    have hhalf : (1 / (2 : ℝ)) * 2 = 1 := by norm_num
    simp only [hhalf, ENNReal.rpow_one] at hs
    have hrpow (x : ℝ≥0∞) : x ^ (2 : ℝ) = x ^ (2 : ℕ) := by
      simpa only [Nat.cast_ofNat] using ENNReal.rpow_natCast x 2
    simpa only [hrpow] using hs
  have h : ‖∫ ω, q ω * U ω * star (V ω) ∂σ‖ₑ ≤
      B * (∫⁻ ω, ‖U ω‖ₑ * ‖V ω‖ₑ ∂σ) := by
    apply (enorm_integral_le_lintegral_enorm _).trans
    rw [← lintegral_const_mul' _ _ hB]
    apply lintegral_mono
    intro ω
    have hsv : ‖star (V ω)‖ₑ = ‖V ω‖ₑ := by
      rw [← ofReal_norm_eq_enorm (star (V ω)), norm_star, ofReal_norm_eq_enorm]
    simp only [enorm_mul, hsv, mul_assoc]
    exact mul_le_mul_right' (hq ω) _
  exact (pow_le_pow_left' h 2).trans (by rw [mul_pow]; exact mul_le_mul_left' hp _)

/-- The joint measurability assumption of the shell bound follows from
joint measurability before angular integration. -/
theorem measurable_common_angle_kernel (σ : Measure Ω) [SFinite σ]
    (q U V : (R × K) × Ω → ℂ)
    (hq : Measurable q) (hU : Measurable U) (hV : Measurable V) :
    Measurable (fun p : R × K => ∫ ω, q (p, ω) * U (p, ω) * star (V (p, ω)) ∂σ) := by
  have hc : Measurable (fun z => star (V z)) :=
    Complex.continuous_conj.measurable.comp hV
  exact ((hq.mul hU).mul hc).stronglyMeasurable.integral_prod_right'.measurable

/-- After coefficient separation, averaging the common-angle kernel over a
finite frequency measure costs its squared mass times the independent-angle
energy bound. The radial shell weight may be included in `μ`. -/
theorem separated_common_angle_shell_bound
    (μ : Measure R) [SFinite μ] (ν : Measure K) [IsFiniteMeasure ν] (σ : Measure Ω)
    (q : K → Ω → ℂ) (U V : R → K → Ω → ℂ)
    (hU : ∀ r k, Measurable (U r k)) (hV : ∀ r k, Measurable (V r k))
    (B : ℝ≥0∞) (hB : B ≠ ∞) (hq : ∀ k ω, ‖q k ω‖ₑ ≤ B)
    (hT : Measurable (fun p : R × K => ∫ ω, q p.2 ω * U p.1 p.2 ω *
      star (V p.1 p.2 ω) ∂σ))
    (C : ℝ≥0∞) (hC : ∀ k, (∫⁻ r, (∫⁻ ω, ‖U r k ω‖ₑ ^ 2 ∂σ) *
      (∫⁻ ω, ‖V r k ω‖ₑ ^ 2 ∂σ) ∂μ) ≤ C) :
    (∫⁻ r, ‖∫ k, ∫ ω, q k ω * U r k ω * star (V r k ω) ∂σ ∂ν‖ₑ ^ 2 ∂μ) ≤
      (ν Set.univ) ^ 2 * (B ^ 2 * C) := by
  apply separated_shell_l2_bound μ ν _ hT
  intro k
  calc
    _ ≤ ∫⁻ r, B ^ 2 * ((∫⁻ ω, ‖U r k ω‖ₑ ^ 2 ∂σ) *
        (∫⁻ ω, ‖V r k ω‖ₑ ^ 2 ∂σ)) ∂μ :=
      lintegral_mono fun r => common_angle_sq_le_independent σ _ _ _ (hU r k) (hV r k)
        B hB (hq k)
    _ ≤ B ^ 2 * C := by
      rw [lintegral_const_mul' _ _ (ENNReal.pow_ne_top hB)]
      exact mul_le_mul_left' (hC k) _

end Falconer
