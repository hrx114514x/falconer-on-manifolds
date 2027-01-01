import Falconer.FourierSeparation
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! The conjugated endpoint in the common-angle energy gets the negative
frequency modulation. The endpoint weights themselves need only be measurable. -/

open MeasureTheory
open scoped SchwartzMap RealInnerProductSpace

namespace Falconer

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  [FiniteDimensional ℝ W] [MeasurableSpace W] [BorelSpace W]

omit [FiniteDimensional ℝ W] [MeasurableSpace W] [BorelSpace W] in
theorem conj_endpointChar_neg (ξ x : W) :
    star (endpointChar (-ξ) x) = endpointChar ξ x := by
  change (starRingEnd ℂ) (endpointChar (-ξ) x) = endpointChar ξ x
  rw [endpointChar, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I]
  unfold endpointChar
  rw [inner_neg_left]
  congr 1
  push_cast
  ring

theorem schwartz_separate_conjugated_pairing (f : 𝓢(W, ℂ))
    (μ ν : Measure W) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (A B : W → ℂ) (hA : Measurable A) (hB : Measurable B)
    {a b : ℝ} (ha : 0 ≤ a)
    (hAb : ∀ x, ‖A x‖ ≤ a) (hBb : ∀ y, ‖B y‖ ≤ b) :
    (∫ z : W × W, f (z.1 + z.2) * A z.1 * star (B z.2) ∂μ.prod ν) =
      ∫ ξ : W, separatedCoefficient f ξ *
        (∫ x, endpointChar ξ x * A x ∂μ) *
        star (∫ y, endpointChar (-ξ) y * B y ∂ν) ∂separationMeasure := by
  have hc : Measurable (fun y => star (B y)) := Complex.continuous_conj.measurable.comp hB
  rw [schwartz_separate_endpoint_pairing f μ ν A (fun y => star (B y)) hA
    hc ha hAb (fun y => by simpa only [norm_star] using hBb y)]
  apply integral_congr_ae
  filter_upwards [] with ξ
  congr 1
  change _ = (starRingEnd ℂ) _
  rw [← integral_conj]
  apply integral_congr_ae
  filter_upwards [] with y
  rw [map_mul]
  change _ = star (endpointChar (-ξ) y) * star (B y)
  rw [conj_endpointChar_neg]

/-- Swap the separated frequency integral outside the common-angle pairing.
Joint integrability is explicit, so no differentiability of either endpoint
profile enters the Fubini step. -/
theorem schwartz_separate_angular_pairing
    {Ω : Type*} [MeasurableSpace Ω] (σ : Measure Ω) [SFinite σ]
    (f : Ω → 𝓢(W, ℂ)) (μ ν : Measure W) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (A B : Ω → W → ℂ) (hA : ∀ ω, Measurable (A ω)) (hB : ∀ ω, Measurable (B ω))
    {a b : ℝ} (ha : 0 ≤ a)
    (hAb : ∀ ω x, ‖A ω x‖ ≤ a) (hBb : ∀ ω y, ‖B ω y‖ ≤ b)
    (hI : Integrable (fun p : Ω × W => separatedCoefficient (f p.1) p.2 *
        (∫ x, endpointChar p.2 x * A p.1 x ∂μ) *
        star (∫ y, endpointChar (-p.2) y * B p.1 y ∂ν))
        (σ.prod separationMeasure)) :
    (∫ ω, ∫ z : W × W, f ω (z.1 + z.2) * A ω z.1 * star (B ω z.2) ∂μ.prod ν ∂σ) =
      ∫ ξ : W, ∫ ω, separatedCoefficient (f ω) ξ *
        (∫ x, endpointChar ξ x * A ω x ∂μ) *
        star (∫ y, endpointChar (-ξ) y * B ω y ∂ν) ∂σ ∂separationMeasure := by
  simp_rw [schwartz_separate_conjugated_pairing (f _) μ ν (A _) (B _)
    (hA _) (hB _) ha (hAb _) (hBb _)]
  exact integral_integral_swap hI

set_option maxHeartbeats 1000000 in
/-- A uniform bound on the normalized coefficient makes the frequency-angle
Fubini integrability automatic for finite measures and bounded joint
measurable endpoint profiles. -/
theorem integrable_conjugated_frequency_angle
    {Ω : Type*} [MeasurableSpace Ω] (σ : Measure Ω) [IsFiniteMeasure σ]
    (q : Ω × W → ℂ) (hq : Measurable q) {Q : ℝ} (hqB : ∀ p, ‖q p‖ ≤ Q)
    (μ ν : Measure W) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (A B : Ω × W → ℂ) (hA : Measurable A) (hB : Measurable B)
    {a b : ℝ} (ha : 0 ≤ a)
    (hAb : ∀ p, ‖A p‖ ≤ a) (hBb : ∀ p, ‖B p‖ ≤ b) :
    Integrable (fun p : Ω × W => q p *
      (∫ x, endpointChar p.2 x * A (p.1, x) ∂μ) *
      star (∫ y, endpointChar (-p.2) y * B (p.1, y) ∂ν))
      (σ.prod separationMeasure) := by
  have hc : Continuous (Function.uncurry (endpointChar : W → W → ℂ)) := by
    unfold Function.uncurry endpointChar
    fun_prop
  have hU : Measurable (fun p : (Ω × W) × W =>
      endpointChar p.1.2 p.2 * A (p.1.1, p.2)) :=
    (hc.measurable.comp (measurable_fst.snd.prodMk measurable_snd)).mul
      (hA.comp (measurable_fst.fst.prodMk measurable_snd))
  have hV : Measurable (fun p : (Ω × W) × W =>
      endpointChar (-p.1.2) p.2 * B (p.1.1, p.2)) :=
    (hc.measurable.comp (measurable_fst.snd.neg.prodMk measurable_snd)).mul
      (hB.comp (measurable_fst.fst.prodMk measurable_snd))
  let U (p : Ω × W) := ∫ x, endpointChar p.2 x * A (p.1, x) ∂μ
  let V (p : Ω × W) := ∫ y, endpointChar (-p.2) y * B (p.1, y) ∂ν
  have hum : Measurable U := (hU.stronglyMeasurable.integral_prod_right' (ν := μ)).measurable
  have hvm : Measurable V := (hV.stronglyMeasurable.integral_prod_right' (ν := ν)).measurable
  have hj : Measurable (fun p => q p * U p * star (V p)) :=
    (hq.mul hum).mul (Complex.continuous_conj.measurable.comp hvm)
  change Integrable (fun p => q p * U p * star (V p)) (σ.prod separationMeasure)
  apply (integrable_const (Q * (μ.real Set.univ * a) * (ν.real Set.univ * b))).mono'
    hj.aestronglyMeasurable
  filter_upwards [] with p
  change ‖q p * U p * star (V p)‖ ≤ Q * (μ.real Set.univ * a) * (ν.real Set.univ * b)
  rw [norm_mul, norm_mul, norm_star]
  have hu : ‖U p‖ ≤ μ.real Set.univ * a := by
    rw [mul_comm]
    exact norm_integral_le_of_norm_le_const (μ := μ) (C := a)
      (f := fun x => endpointChar p.2 x * A (p.1, x))
      (Filter.Eventually.of_forall fun x => by
        simpa only [norm_mul, norm_endpointChar, one_mul] using hAb (p.1,x))
  have hv : ‖V p‖ ≤ ν.real Set.univ * b := by
    rw [mul_comm]
    exact norm_integral_le_of_norm_le_const (μ := ν) (C := b)
      (f := fun y => endpointChar (-p.2) y * B (p.1, y))
      (Filter.Eventually.of_forall fun y => by
        simpa only [norm_mul, norm_endpointChar, one_mul] using hBb (p.1,y))
  have hQ : 0 ≤ Q := (norm_nonneg _).trans (hqB p)
  exact mul_le_mul (mul_le_mul (hqB p) hu (norm_nonneg _) hQ)
    hv (norm_nonneg _) (mul_nonneg hQ (mul_nonneg ENNReal.toReal_nonneg ha))

end Falconer
