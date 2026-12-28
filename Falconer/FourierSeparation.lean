import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.Distribution.FourierSchwartz

/-! Spatial Fourier inversion gives separated endpoint characters, with a
single fixed integrable frequency weight. No regularity of endpoint masks
is needed for this representation of the smooth coefficient. -/

open Filter MeasureTheory
open scoped ENNReal FourierTransform RealInnerProductSpace SchwartzMap

namespace Falconer
set_option linter.unusedSectionVars false

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

noncomputable def endpointChar (ξ x : V) : ℂ :=
  Complex.exp (((2 * Real.pi * ⟪ξ, x⟫ : ℝ) : ℂ) * Complex.I)

theorem endpointChar_add (ξ x y : V) :
    endpointChar ξ (x + y) = endpointChar ξ x * endpointChar ξ y := by
  unfold endpointChar
  rw [inner_add_right, mul_add, Complex.ofReal_add, add_mul, Complex.exp_add]

theorem norm_endpointChar (ξ x : V) : ‖endpointChar ξ x‖ = 1 := by
  exact Complex.norm_exp_ofReal_mul_I _

noncomputable def separationWeight (ξ : V) : ℝ :=
  (1 + ‖ξ‖) ^ (-((Module.finrank ℝ V + 1 : ℕ) : ℝ))

theorem separationWeight_pos (ξ : V) : 0 < separationWeight ξ := by
  unfold separationWeight
  exact Real.rpow_pos_of_pos (by positivity) _

theorem integrable_separationWeight : Integrable (separationWeight : V → ℝ) := by
  unfold separationWeight
  apply integrable_one_add_norm
  push_cast
  linarith

noncomputable def separatedCoefficient (f : V → ℂ) (ξ : V) : ℂ :=
  (𝓕 f) ξ / (separationWeight ξ : ℂ)

/-- This applies to the sum of the two embedded endpoint coordinates in
the Euclidean product, so each character depends on just one endpoint. -/
theorem schwartz_separated_fourier_inversion (f : 𝓢(V, ℂ)) (x y : V) :
    f (x + y) = ∫ ξ : V, (separationWeight ξ : ℂ) *
      separatedCoefficient f ξ * endpointChar ξ x * endpointChar ξ y := by
  have h := f.continuous.fourier_inversion f.integrable
    (SchwartzMap.fourierTransformCLM ℂ f).integrable
  calc
    f (x + y) = 𝓕⁻ (𝓕 (f : V → ℂ)) (x + y) := (congrFun h _).symm
    _ = _ := by
      rw [Real.fourierIntegralInv_eq']
      apply integral_congr_ae
      filter_upwards [] with ξ
      change endpointChar ξ (x + y) * (𝓕 (f : V → ℂ)) ξ = _
      rw [endpointChar_add, separatedCoefficient]
      have hn : (separationWeight ξ : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (separationWeight_pos ξ).ne'
      field_simp
      ring

/-- The normalization is bounded by a finite derivative budget uniformly
in frequency, including frequency zero. The same statement can be applied
to a supplied Schwartz spatial coefficient for each angular derivative. -/
theorem norm_separatedCoefficient_le (f : 𝓢(V, ℂ)) (ξ : V) :
    let l := Module.finrank ℝ V + 1
    ‖separatedCoefficient f ξ‖ ≤
      2 ^ l * ((∫ x : V, ‖f x‖) +
        2 ^ l * ∑ j ∈ Finset.range (l + 1), ∫ x : V, ‖iteratedFDeriv ℝ j f x‖) := by
  dsimp only
  let l := Module.finrank ℝ V + 1
  have hb (n : ℕ) (q : V) :=
    Real.pow_mul_norm_iteratedFDeriv_fourierIntegral_le
      (K := ⊤) (N := ⊤) (k := 0) (n := n)
      (f.smooth ⊤) (fun a b _ _ => f.integrable_pow_mul_iteratedFDeriv volume a b)
      (by simp) (by simp) q
  have h₀ : ‖(𝓕 (f : V → ℂ)) ξ‖ ≤ ∫ x : V, ‖f x‖ := by
    simpa using hb 0 ξ
  have h₁ : ‖ξ‖ ^ l * ‖(𝓕 (f : V → ℂ)) ξ‖ ≤
      2 ^ l * ∑ j ∈ Finset.range (l + 1), ∫ x : V, ‖iteratedFDeriv ℝ j f x‖ := by
    simpa [l, Finset.singleton_product] using hb l ξ
  have hh := SchwartzMap.pow_mul_le_of_le_of_pow_mul_le
    (k := 0) (l := l) (norm_nonneg ξ) (norm_nonneg ((𝓕 (f : V → ℂ)) ξ)) h₀
      (by simpa using h₁)
  rw [separatedCoefficient, norm_div, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (separationWeight_pos ξ), div_le_iff₀ (separationWeight_pos ξ)]
  simpa [separationWeight, l] using hh

noncomputable def separationMeasure : Measure V :=
  volume.withDensity (fun ξ : V => ENNReal.ofReal (separationWeight ξ))

instance separationMeasure_isFiniteMeasure : IsFiniteMeasure (separationMeasure : Measure V) :=
  isFiniteMeasure_withDensity_ofReal (integrable_separationWeight (V := V)).2

theorem continuous_separationWeight : Continuous (separationWeight : V → ℝ) := by
  unfold separationWeight
  exact (continuous_const.add continuous_norm).rpow continuous_const
    (fun ξ => Or.inl (by positivity))

theorem schwartz_separated_weighted_inversion (f : 𝓢(V, ℂ)) (x y : V) :
    f (x + y) = ∫ ξ : V, separatedCoefficient f ξ * endpointChar ξ x *
      endpointChar ξ y ∂separationMeasure := by
  rw [separationMeasure, integral_withDensity_eq_integral_toReal_smul
    (continuous_separationWeight (V := V)).measurable.ennreal_ofReal
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  rw [schwartz_separated_fourier_inversion f x y]
  apply integral_congr_ae
  filter_upwards [] with ξ
  rw [ENNReal.toReal_ofReal (separationWeight_pos ξ).le, Complex.real_smul]
  ring

/-- Separate two bounded measurable endpoint factors before carrying out
the spatial pairing. The normalized smooth coefficient stays on the
frequency side. No spatial derivative of either factor is used. -/
theorem schwartz_separate_endpoint_pairing (f : 𝓢(V, ℂ))
    (μ ν : Measure V) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (A B : V → ℂ) (hA : Measurable A) (hB : Measurable B)
    {a b : ℝ} (ha : 0 ≤ a)
    (hAb : ∀ x, ‖A x‖ ≤ a) (hBb : ∀ y, ‖B y‖ ≤ b) :
    (∫ z : V × V, f (z.1 + z.2) * A z.1 * B z.2 ∂μ.prod ν) =
      ∫ ξ : V, separatedCoefficient f ξ *
        (∫ x, endpointChar ξ x * A x ∂μ) *
        (∫ y, endpointChar ξ y * B y ∂ν) ∂separationMeasure := by
  let J (z : V × V) (ξ : V) :=
    separatedCoefficient f ξ * (endpointChar ξ z.1 * A z.1) * (endpointChar ξ z.2 * B z.2)
  let l := Module.finrank ℝ V + 1
  let K := 2 ^ l * ((∫ x : V, ‖f x‖) +
    2 ^ l * ∑ j ∈ Finset.range (l + 1), ∫ x : V, ‖iteratedFDeriv ℝ j f x‖)
  have hK (ξ : V) : ‖separatedCoefficient f ξ‖ ≤ K := norm_separatedCoefficient_le f ξ
  have hc : Continuous (separatedCoefficient (f : V → ℂ)) := by
    apply (SchwartzMap.fourierTransformCLM ℂ f).continuous.div
      (Complex.continuous_ofReal.comp continuous_separationWeight)
    exact fun ξ => Complex.ofReal_ne_zero.mpr (separationWeight_pos ξ).ne'
  have hχ : Continuous (Function.uncurry (endpointChar : V → V → ℂ)) := by
    unfold Function.uncurry endpointChar
    fun_prop
  have hJ : Measurable (Function.uncurry J) := by
    dsimp [Function.uncurry, J]
    exact ((hc.measurable.comp measurable_snd).mul
      ((hχ.measurable.comp (measurable_snd.prodMk measurable_fst.fst)).mul
        (hA.comp measurable_fst.fst))).mul
      ((hχ.measurable.comp (measurable_snd.prodMk measurable_fst.snd)).mul
        (hB.comp measurable_fst.snd))
  have hI : Integrable (Function.uncurry J) ((μ.prod ν).prod separationMeasure) := by
    apply (integrable_const (K * a * b)).mono' hJ.aestronglyMeasurable
    filter_upwards [] with p
    simp only [Function.uncurry, J, norm_mul, norm_endpointChar, one_mul]
    gcongr
    · exact hK _
    · exact hAb _
    · exact hBb _
  calc
    _ = ∫ z : V × V, ∫ ξ : V, J z ξ ∂separationMeasure ∂μ.prod ν := by
      apply integral_congr_ae
      filter_upwards [] with z
      rw [schwartz_separated_weighted_inversion f z.1 z.2, ← integral_mul_const, ← integral_mul_const]
      apply integral_congr_ae
      filter_upwards [] with ξ
      dsimp [J]
      ring
    _ = ∫ ξ : V, ∫ z : V × V, J z ξ ∂μ.prod ν ∂separationMeasure :=
      integral_integral_swap hI
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [] with ξ
      have h (z : V × V) :
          J z ξ = separatedCoefficient f ξ *
            ((endpointChar ξ z.1 * A z.1) * (endpointChar ξ z.2 * B z.2)) := by
        simp only [J, mul_assoc]
      simp_rw [h]
      rw [integral_const_mul, integral_prod_mul (μ := μ) (ν := ν)
        (fun x => endpointChar ξ x * A x) (fun y => endpointChar ξ y * B y), mul_assoc]

end Falconer
