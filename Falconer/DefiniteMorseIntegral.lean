import Falconer.CompactSchwartzAmplitude
import Falconer.GaussianScale
import Mathlib.MeasureTheory.Function.Jacobian

/-! Convert an exactly quadratic local phase in a supplied inverse chart to
the checked finite-dimensional Gaussian expansion. The determinant is of
the inverse chart, in the quadratic coordinates. -/

open Set MeasureTheory
open scoped FourierTransform ContDiff SchwartzMap Nat

namespace Falconer
set_option linter.unusedSectionVars false

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

noncomputable def realPhaseExp (freq h : ℝ) : ℂ :=
  Complex.exp (((freq * h : ℝ) : ℂ) * Complex.I)

theorem norm_realPhaseExp (freq h : ℝ) : ‖realPhaseExp freq h‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

theorem realPhaseExp_add (freq a b : ℝ) :
    realPhaseExp freq (a + b) = realPhaseExp freq a * realPhaseExp freq b := by
  rw [realPhaseExp, mul_add, Complex.ofReal_add, add_mul, Complex.exp_add]
  rfl

omit [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
theorem realPhaseExp_definite (freq s : ℝ) (x : V) :
    realPhaseExp freq (s * ‖x‖ ^ 2 / 2) =
      gaussianWeight (((-(freq * s) / 2 : ℝ) : ℂ) * Complex.I) x := by
  unfold realPhaseExp gaussianWeight
  congr 1
  push_cast
  ring

/-- The exact finite-dimensional integral in an inverse quadratic chart.
The global supplied amplitude agrees with the Jacobian-adjusted amplitude
on the coordinate domain and vanishes outside. -/
theorem definite_morse_integral_eq
    (g : V → V) (Dg : V → V →L[ℝ] V) {U : Set V}
    (hU : MeasurableSet U) (hg : InjOn g U)
    (hD : ∀ x ∈ U, HasFDerivWithinAt g (Dg x) U x)
    (phase : V → ℝ) (a A : V → ℂ) (v s freq : ℝ)
    (hphase : ∀ x ∈ U, phase (g x) = v + s * ‖x‖ ^ 2 / 2)
    (hA : ∀ x ∈ U, A x = |(Dg x).det| • a (g x))
    (hA0 : ∀ x ∉ U, A x = 0) :
    (∫ y in g '' U, a y * realPhaseExp freq (phase y)) =
      realPhaseExp freq v *
        ∫ x : V, A x * gaussianWeight (((-(freq * s) / 2 : ℝ) : ℂ) * Complex.I) x := by
  rw [integral_image_eq_integral_abs_det_fderiv_smul volume hU hD hg, ← integral_const_mul]
  let F (x : V) := realPhaseExp freq v *
    (A x * gaussianWeight (((-(freq * s) / 2 : ℝ) : ℂ) * Complex.I) x)
  have hz : (∫ x in U, F x) = ∫ x, F x :=
    setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by simp [F, hA0 x hx])
  change _ = ∫ x, F x
  rw [← hz]
  dsimp only [F]
  apply setIntegral_congr_fun hU
  intro x hx
  dsimp only
  rw [hphase x hx, realPhaseExp_add, realPhaseExp_definite, hA x hx, Complex.real_smul,
    Complex.real_smul]
  ring


/-- The full truncated quadratic expansion transports to the inverse chart.
The only moment is of the transformed amplitude, not of the original phase. -/
theorem definite_morse_integral_expansion
    (g : V → V) (Dg : V → V →L[ℝ] V) {U : Set V}
    (hU : MeasurableSet U) (hg : InjOn g U)
    (hD : ∀ x ∈ U, HasFDerivWithinAt g (Dg x) U x)
    (phase : V → ℝ) (a A : V → ℂ) (v s freq : ℝ)
    (hphase : ∀ x ∈ U, phase (g x) = v + s * ‖x‖ ^ 2 / 2)
    (hA : ∀ x ∈ U, A x = |(Dg x).det| • a (g x))
    (hA0 : ∀ x ∉ U, A x = 0)
    (hsmooth : ContDiff ℝ ∞ A) (hsupp : HasCompactSupport A)
    (hfreq : freq ≠ 0) (hs : s ≠ 0) (n : ℕ) :
    let r := -(freq * s) / 2
    let C := ((Real.pi : ℂ) / ((r : ℂ) * Complex.I)) ^ (Module.finrank ℝ V / 2 : ℂ)
    let c := Real.pi ^ 2 / r
    ‖(∫ y in g '' U, a y * realPhaseExp freq (phase y)) -
      realPhaseExp freq v * (C *
        ∫ ξ : V, (𝓕 A) ξ * imaginaryQuadraticTaylor n c ‖ξ‖)‖ ≤
      (Real.pi / |r|) ^ ((Module.finrank ℝ V : ℝ) / 2) *
        ((Real.pi ^ 2 / |r|) ^ (n + 1) / (n ! : ℝ)) *
          ∫ ξ : V, ‖(𝓕 A) ξ‖ * (‖ξ‖ ^ 2) ^ (n + 1) := by
  dsimp only
  let r := -(freq * s) / 2
  have hr : r ≠ 0 := div_ne_zero (neg_ne_zero.mpr (mul_ne_zero hfreq hs)) (by norm_num)
  rw [definite_morse_integral_eq g Dg hU hg hD phase a A v s freq hphase hA hA0,
    ← mul_sub, norm_mul, norm_realPhaseExp, one_mul]
  exact quadratic_stationary_phase_frequency_budget n hr (compactSchwartzAmplitude A hsmooth hsupp)

/-- A supplied inverse Morse chart and a smooth compact transformed
amplitude give a localized leading-term estimate at either sign. -/
theorem definite_morse_integral_leading
    (g : V → V) (Dg : V → V →L[ℝ] V) {U : Set V}
    (hU : MeasurableSet U) (hg : InjOn g U)
    (hD : ∀ x ∈ U, HasFDerivWithinAt g (Dg x) U x)
    (phase : V → ℝ) (a A : V → ℂ) (v s freq : ℝ)
    (hphase : ∀ x ∈ U, phase (g x) = v + s * ‖x‖ ^ 2 / 2)
    (hA : ∀ x ∈ U, A x = |(Dg x).det| • a (g x))
    (hA0 : ∀ x ∉ U, A x = 0)
    (hsmooth : ContDiff ℝ ∞ A) (hsupp : HasCompactSupport A)
    (hfreq : freq ≠ 0) (hs : s ≠ 0) :
    let r := -(freq * s) / 2
    let C := ((Real.pi : ℂ) / ((r : ℂ) * Complex.I)) ^ (Module.finrank ℝ V / 2 : ℂ)
    ‖(∫ y in g '' U, a y * realPhaseExp freq (phase y)) -
      realPhaseExp freq v * (C * A 0)‖ ≤
      (Real.pi / |r|) ^ ((Module.finrank ℝ V : ℝ) / 2) *
        (Real.pi ^ 2 / |r|) * ∫ ξ : V, ‖(𝓕 A) ξ‖ * ‖ξ‖ ^ 2 := by
  dsimp only
  let r := -(freq * s) / 2
  have hr : r ≠ 0 := div_ne_zero (neg_ne_zero.mpr (mul_ne_zero hfreq hs)) (by norm_num)
  let f := compactSchwartzAmplitude A hsmooth hsupp
  have hF : Integrable (𝓕 A) := (SchwartzMap.fourierTransformCLM ℂ f).integrable
  have hinv : (∫ ξ : V, (𝓕 A) ξ) = A 0 := by
    have he := congrFun (hsmooth.continuous.fourier_inversion f.integrable hF) (0 : V)
    change (𝓕⁻ (𝓕 A)) (0 : V) = A 0 at he
    rw [Real.fourierIntegralInv_eq'] at he
    simpa using he
  have h := definite_morse_integral_expansion g Dg hU hg hD phase a A v s freq
    hphase hA hA0 hsmooth hsupp hfreq hs 0
  dsimp only at h
  simpa [imaginaryQuadraticTaylor, hinv] using h

/-- A nonzero local amplitude at the stationary point gives a nonzero leading
term. The zero-dimensional case is included. -/
theorem definite_morse_leading_ne_zero (v freq r : ℝ) (hr : r ≠ 0) {a₀ : ℂ}
    (ha₀ : a₀ ≠ 0) :
    realPhaseExp freq v *
      ((((Real.pi : ℂ) / ((r : ℂ) * Complex.I)) ^
        (Module.finrank ℝ V / 2 : ℂ)) * a₀) ≠ 0 := by
  apply mul_ne_zero (Complex.exp_ne_zero _)
  apply mul_ne_zero _ ha₀
  apply norm_ne_zero_iff.mp
  rw [gaussian_kernel_prefactor_norm]
  exact (Real.rpow_pos_of_pos (div_pos Real.pi_pos (abs_pos.mpr hr)) _).ne'

end Falconer
