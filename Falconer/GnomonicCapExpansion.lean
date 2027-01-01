import Falconer.GnomonicMorseIntegral
import Falconer.MorseFourierBudget
import Falconer.MorseMomentBridge

/-! The genuine spherical cap integral, with its gnomonic density, has
the signed finite-word Gaussian expansion and the fixed-support jet error. -/
open Set Metric MeasureTheory
open scoped InnerProductSpace ContDiff FourierTransform SchwartzMap Nat

namespace Falconer

variable {E V ι : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [Fintype ι]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V]

theorem gnomonic_cap_expansion_word_budget
    (e : V) (T : E →ₗᵢ[ℝ] V) (he : ‖e‖ = 1) (horth : ∀ z, ⟪e,T z⟫_ℝ = 0)
    (L : (ℝ × E) ≃L[ℝ] V) (hL : ∀ t z, L (t,z) = t • e + T z)
    (g : E → E) (Dg : E → E →L[ℝ] E) {U : Set E}
    (hU : MeasurableSet U) (hg : InjOn g U)
    (hD : ∀ x ∈ U, HasFDerivWithinAt g (Dg x) U x)
    (phase : sphere (0 : V) 1 → ℝ) (a : sphere (0 : V) 1 → ℂ) (F : E → ℂ)
    (v s freq : ℝ)
    (hphase : ∀ x ∈ U, phase (gnomonicSphereChart e T he horth (g x)) = v + s * ‖x‖ ^ 2 / 2)
    (hF : ∀ x ∈ U, F x = gnomonicMorseDensity (Module.finrank ℝ V) g Dg x •
      a (gnomonicSphereChart e T he horth (g x)))
    (hF0 : ∀ x ∉ U, F x = 0)
    (hsmooth : ContDiff ℝ ∞ F) {K : Set E} (hK : IsCompact K) (hS : tsupport F ⊆ K)
    (hfreq : freq ≠ 0) (hs : s ≠ 0) (n : ℕ) (basis : OrthonormalBasis ι ℝ E)
    {A B : ℝ} (hA : 1 ≤ A) (hB : 0 ≤ B)
    (hJ : ∀ j ≤ 2 * (n + 1) + (Module.finrank ℝ E + 1), ∀ x ∈ K,
      ‖iteratedFDeriv ℝ j F x‖ ≤ B * A ^ j) :
    let lam := -(freq * s)
    let r := lam / 2
    let C := ((Real.pi : ℂ) / ((r : ℂ) * Complex.I)) ^ (Module.finrank ℝ E / 2 : ℂ)
    ‖(∫ w in (gnomonicSphereChart e T he horth) '' (g '' U),
      a w * realPhaseExp freq (phase w) ∂(volume : Measure V).toSphere) -
      realPhaseExp freq v * (C *
        ∑ j ∈ Finset.range (n + 1), ((j ! : ℂ)⁻¹ * (-Complex.I / (2 * (lam : ℂ))) ^ j) *
          ∑ σ : Fin j → ι, gaussianDirectionWord F (j+j) (repeatedBasisDirections basis σ) 0)‖ ≤
      (Real.pi / |r|) ^ ((Module.finrank ℝ E : ℝ) / 2) *
        ((Real.pi ^ 2 / |r|) ^ (n + 1) / (n ! : ℝ)) *
          (morseFourierConstant E K (2 * (n + 1)) B *
            A ^ (2 * (n + 1) + (Module.finrank ℝ E + 1))) := by
  dsimp only
  let lam := -(freq * s)
  let r := lam / 2
  have hlam : lam ≠ 0 := neg_ne_zero.mpr (mul_ne_zero hfreq hs)
  have hr : r ≠ 0 := div_ne_zero hlam (by norm_num)
  have hsup : HasCompactSupport F := hK.of_isClosed_subset isClosed_closure hS
  let f := compactSchwartzAmplitude F hsmooth hsup
  have heq := gaussian_multiplier_integral_eq_words f basis n hlam
  change (∫ ξ : E, (𝓕 F) ξ * imaginaryQuadraticTaylor n (Real.pi ^ 2 / r) ‖ξ‖) = _ at heq
  rw [show (f : E → ℂ) = F from rfl] at heq
  dsimp only [lam, r] at heq
  rw [gnomonic_morse_integral_eq e T he horth L hL g Dg hU hg hD phase a F v s freq
    hphase hF hF0, ← mul_sub, norm_mul, norm_realPhaseExp, one_mul, ← heq]
  have h := quadratic_stationary_phase_frequency_budget n hr f
  refine h.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  have hj := compact_fourier_moment_le_morse_budget hsmooth hK hS (2 * (n + 1)) hA hB hJ
  simpa only [← pow_mul, mul_comm] using hj

end Falconer
