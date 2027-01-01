import Falconer.DefiniteMorseIntegral
import Falconer.GnomonicMeasure


/-! The angular density and the inverse-coordinate determinant both enter
the exact amplitude in a gnomonic cap. -/

open Set MeasureTheory Metric
open scoped InnerProductSpace FourierTransform ContDiff

namespace Falconer
set_option linter.unusedSectionVars false

variable {E V : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V]

noncomputable def gnomonicMorseDensity (d : ℕ) (g : E → E)
    (Dg : E → E →L[ℝ] E) (x : E) : ℝ :=
  |(Dg x).det| * ((Real.sqrt (1 + ‖g x‖ ^ 2))⁻¹ ^ d)

theorem gnomonicMorseDensity_pos {d : ℕ} {g : E → E} {Dg : E → E →L[ℝ] E} {x : E}
    (hn : (Dg x).det ≠ 0) : 0 < gnomonicMorseDensity d g Dg x := by
  unfold gnomonicMorseDensity
  exact mul_pos (abs_pos.mpr hn) (pow_pos (inv_pos.mpr (Real.sqrt_pos.2 (by positivity))) _)

theorem gnomonic_morse_integral_eq
    (e : V) (T : E →ₗᵢ[ℝ] V) (he : ‖e‖ = 1) (horth : ∀ z, ⟪e,T z⟫_ℝ = 0)
    (L : (ℝ × E) ≃L[ℝ] V) (hL : ∀ t z, L (t,z) = t • e + T z)
    (g : E → E) (Dg : E → E →L[ℝ] E) {U : Set E}
    (hU : MeasurableSet U) (hg : InjOn g U)
    (hD : ∀ x ∈ U, HasFDerivWithinAt g (Dg x) U x)
    (phase : sphere (0 : V) 1 → ℝ) (a : sphere (0 : V) 1 → ℂ) (A : E → ℂ) (v s freq : ℝ)
    (hphase : ∀ x ∈ U, phase (gnomonicSphereChart e T he horth (g x)) = v + s * ‖x‖ ^ 2 / 2)
    (hA : ∀ x ∈ U, A x = gnomonicMorseDensity (Module.finrank ℝ V) g Dg x •
      a (gnomonicSphereChart e T he horth (g x)))
    (hA0 : ∀ x ∉ U, A x = 0) :
    (∫ w in (gnomonicSphereChart e T he horth) '' (g '' U),
      a w * realPhaseExp freq (phase w) ∂(volume : Measure V).toSphere) =
      realPhaseExp freq v *
        ∫ x : E, A x * gaussianWeight (((-(freq * s) / 2 : ℝ) : ℂ) * Complex.I) x := by
  let γ := gnomonicSphereChart e T he horth
  let b (z : E) := ((Real.sqrt (1 + ‖z‖ ^ 2))⁻¹ ^ Module.finrank ℝ V) • a (γ z)
  have hm := measurable_image_of_fderivWithin hU hD hg
  rw [integral_gnomonicSphereChart_image e T he horth L hL hm]
  have heq : (∫ z in g '' U,
      ((Real.sqrt (1 + ‖z‖ ^ 2))⁻¹ ^ Module.finrank ℝ V) •
        (a (γ z) * realPhaseExp freq (phase (γ z)))) =
      ∫ z in g '' U, b z * realPhaseExp freq ((phase ∘ γ) z) := by
    apply setIntegral_congr_fun hm
    intro z _
    change _ = b z * realPhaseExp freq (phase (γ z))
    simp only [b, Complex.real_smul, mul_assoc]
  rw [heq]
  exact definite_morse_integral_eq g Dg hU hg hD (phase ∘ γ) b A v s freq
    hphase (fun x hx => by simp only [hA x hx, gnomonicMorseDensity, b, γ, Complex.real_smul, Complex.ofReal_mul, mul_assoc]) hA0

/-- The cap integral with its actual spherical measure has the local
quadratic leading approximation if the full transformed amplitude is a
smooth compactly supported zero extension. -/
theorem gnomonic_morse_integral_leading
    (e : V) (T : E →ₗᵢ[ℝ] V) (he : ‖e‖ = 1) (horth : ∀ z, ⟪e,T z⟫_ℝ = 0)
    (L : (ℝ × E) ≃L[ℝ] V) (hL : ∀ t z, L (t,z) = t • e + T z)
    (g : E → E) (Dg : E → E →L[ℝ] E) {U : Set E}
    (hU : MeasurableSet U) (hg : InjOn g U)
    (hD : ∀ x ∈ U, HasFDerivWithinAt g (Dg x) U x)
    (phase : sphere (0 : V) 1 → ℝ) (a : sphere (0 : V) 1 → ℂ) (A : E → ℂ) (v s freq : ℝ)
    (hphase : ∀ x ∈ U, phase (gnomonicSphereChart e T he horth (g x)) = v + s * ‖x‖ ^ 2 / 2)
    (hA : ∀ x ∈ U, A x = gnomonicMorseDensity (Module.finrank ℝ V) g Dg x •
      a (gnomonicSphereChart e T he horth (g x)))
    (hA0 : ∀ x ∉ U, A x = 0)
    (hsmooth : ContDiff ℝ ∞ A) (hsupp : HasCompactSupport A)
    (hf : freq ≠ 0) (hs : s ≠ 0) :
    let r := -(freq * s) / 2
    let C := ((Real.pi : ℂ) / ((r : ℂ) * Complex.I)) ^ (Module.finrank ℝ E / 2 : ℂ)
    ‖(∫ w in (gnomonicSphereChart e T he horth) '' (g '' U),
      a w * realPhaseExp freq (phase w) ∂(volume : Measure V).toSphere) -
      realPhaseExp freq v * (C * A 0)‖ ≤
      (Real.pi / |r|) ^ ((Module.finrank ℝ E : ℝ) / 2) *
        (Real.pi ^ 2 / |r|) * ∫ ξ : E, ‖(𝓕 A) ξ‖ * ‖ξ‖ ^ 2 := by
  dsimp only
  let γ := gnomonicSphereChart e T he horth
  let b (z : E) := ((Real.sqrt (1 + ‖z‖ ^ 2))⁻¹ ^ Module.finrank ℝ V) • a (γ z)
  have hm := measurable_image_of_fderivWithin hU hD hg
  rw [integral_gnomonicSphereChart_image e T he horth L hL hm]
  have heq : (∫ z in g '' U,
      ((Real.sqrt (1 + ‖z‖ ^ 2))⁻¹ ^ Module.finrank ℝ V) •
        (a (γ z) * realPhaseExp freq (phase (γ z)))) =
      ∫ z in g '' U, b z * realPhaseExp freq ((phase ∘ γ) z) := by
    apply setIntegral_congr_fun hm
    intro z _
    change _ = b z * realPhaseExp freq (phase (γ z))
    simp only [b, Complex.real_smul, mul_assoc]
  rw [heq]
  exact definite_morse_integral_leading g Dg hU hg hD (phase ∘ γ) b A v s freq
    hphase (fun x hx => by simp only [hA x hx, gnomonicMorseDensity, b, γ, Complex.real_smul, Complex.ofReal_mul, mul_assoc])
    hA0 hsmooth hsupp hf hs

end Falconer
