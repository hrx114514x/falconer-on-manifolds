import Falconer.GaussianFiniteDimensional

/-! Explicit decay rates for the definite quadratic Fourier remainder. -/

open MeasureTheory
open scoped FourierTransform SchwartzMap Nat

namespace Falconer

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
theorem gaussian_kernel_prefactor_norm {r : ℝ} :
    ‖((Real.pi : ℂ) / ((r : ℂ) * Complex.I)) ^ (Module.finrank ℝ V / 2 : ℂ)‖ =
      (Real.pi / |r|) ^ ((Module.finrank ℝ V : ℝ) / 2) := by
  have he := Complex.norm_cpow_real
    ((Real.pi : ℂ) / ((r : ℂ) * Complex.I)) ((Module.finrank ℝ V : ℝ) / 2)
  simpa only [Complex.ofReal_div, Complex.ofReal_natCast, Complex.ofReal_ofNat,
    norm_div, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos Real.pi_pos] using he

/-- The error of the definite quadratic expansion at nonzero frequency decays
with the dimension prefactor and one inverse power per omitted multiplier order. -/
theorem quadratic_stationary_phase_frequency_budget
    (n : ℕ) {r : ℝ} (hr : r ≠ 0) (f : 𝓢(V, ℂ)) :
    let C := ((Real.pi : ℂ) / ((r : ℂ) * Complex.I)) ^ (Module.finrank ℝ V / 2 : ℂ)
    let c := Real.pi ^ 2 / r
    ‖(∫ x : V, f x * gaussianWeight ((r : ℂ) * Complex.I) x) -
      C * (∫ ξ : V, (𝓕 (f : V → ℂ)) ξ * imaginaryQuadraticTaylor n c (‖ξ‖))‖ ≤
      (Real.pi / |r|) ^ ((Module.finrank ℝ V : ℝ) / 2) *
      ((Real.pi ^ 2 / |r|) ^ (n + 1) / (n ! : ℝ)) *
        ∫ ξ : V, ‖(𝓕 (f : V → ℂ)) ξ‖ * (‖ξ‖ ^ 2) ^ (n + 1) := by
  have hF : Integrable (𝓕 (f : V → ℂ)) := by
    simpa only [SchwartzMap.fourierTransformCLM_apply] using
      (SchwartzMap.fourierTransformCLM ℂ f).integrable
  have h := quadratic_stationary_phase_finite_dimensional n hr f.continuous f.integrable hF
    (schwartz_fourier_moment_fd f n)
  simpa only [gaussian_kernel_prefactor_norm, abs_div, abs_of_nonneg (sq_nonneg Real.pi),
    mul_assoc] using h

end Falconer
