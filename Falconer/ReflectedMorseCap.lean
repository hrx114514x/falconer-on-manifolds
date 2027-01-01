import Falconer.GnomonicMorseIntegral

/-! Reflect both the pole and frame. The same Gaussian coordinate map and
density give the opposite stationary sign, with the actual reflected symbol. -/

open Set Metric MeasureTheory
open scoped InnerProductSpace

namespace Falconer

variable {E V : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]

def reflectedMorseFrame (T : E →ₗᵢ[ℝ] V) : E →ₗᵢ[ℝ] V :=
  (LinearIsometryEquiv.neg ℝ (E := V)).toLinearIsometry.comp T

@[simp] theorem reflectedMorseFrame_apply (T : E →ₗᵢ[ℝ] V) (x : E) :
    reflectedMorseFrame T x = -T x := rfl

theorem reflectedMorseFrame_orth (e : V) (T : E →ₗᵢ[ℝ] V)
    (horth : ∀ z, ⟪e,T z⟫_ℝ = 0) (z : E) :
    ⟪-e,reflectedMorseFrame T z⟫_ℝ = 0 := by
  simpa using horth z

def morseAntipode (w : sphere (0 : V) 1) : sphere (0 : V) 1 :=
  ⟨-w.1, by
    have h := mem_sphere.mp w.2
    simp [dist_eq_norm] at h ⊢⟩

theorem gnomonicSphereChart_reflected (e : V) (T : E →ₗᵢ[ℝ] V)
    (he : ‖e‖ = 1) (horth : ∀ z, ⟪e,T z⟫_ℝ = 0) (z : E) :
    gnomonicSphereChart (-e) (reflectedMorseFrame T) (by simpa using he)
        (reflectedMorseFrame_orth e T horth) z =
      morseAntipode (gnomonicSphereChart e T he horth z) := by
  apply Subtype.ext
  change gnomonicChart (-e) (reflectedMorseFrame T) z = -gnomonicChart e T z
  simp only [gnomonicChart, reflectedMorseFrame_apply]
  rw [show -e + -T z = -(e + T z) by abel, smul_neg]

theorem reflectedMorse_phase (e : V) (T : E →ₗᵢ[ℝ] V)
    (he : ‖e‖ = 1) (horth : ∀ z, ⟪e,T z⟫_ℝ = 0)
    (phase : sphere (0 : V) 1 → ℝ) (hodd : ∀ w, phase (morseAntipode w) = -phase w)
    (z : E) (x : E) (v s : ℝ)
    (h : phase (gnomonicSphereChart e T he horth z) = v + s * ‖x‖ ^ 2 / 2) :
    phase (gnomonicSphereChart (-e) (reflectedMorseFrame T) (by simpa using he)
      (reflectedMorseFrame_orth e T horth) z) = -v + (-s) * ‖x‖ ^ 2 / 2 := by
  rw [gnomonicSphereChart_reflected e T he horth, hodd, h]
  ring

/-- The positive and reflected frames have disjoint whole hemispheres. -/
theorem reflectedMorse_range_disjoint [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] (e : V) (T : E →ₗᵢ[ℝ] V)
    (he : ‖e‖ = 1) (horth : ∀ z, ⟪e,T z⟫_ℝ = 0) :
    Disjoint (range (gnomonicSphereChart e T he horth))
      (range (gnomonicSphereChart (-e) (reflectedMorseFrame T) (by simpa using he)
        (reflectedMorseFrame_orth e T horth))) := by
  rw [Set.disjoint_left]
  rintro _ ⟨p, rfl⟩ ⟨q, h⟩
  rw [gnomonicSphereChart_reflected e T he horth] at h
  have heq := congrArg (fun w : sphere (0 : V) 1 => ⟪e,w.1⟫_ℝ) h
  change ⟪e, -gnomonicChart e T q⟫_ℝ = ⟪e, gnomonicChart e T p⟫_ℝ at heq
  rw [inner_neg_right, inner_gnomonicChart_pole e T he horth,
    inner_gnomonicChart_pole e T he horth] at heq
  have hp : 0 < (Real.sqrt (1 + ‖p‖ ^ 2))⁻¹ := by positivity
  have hq : 0 < (Real.sqrt (1 + ‖q‖ ^ 2))⁻¹ := by positivity
  linarith

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

/-- Exact reflected cap integral. The unchanged density acts on the
symbol at the antipodal point, not its complex conjugate. -/
theorem reflectedMorse_cap_integral_eq
    (e : V) (T : E →ₗᵢ[ℝ] V) (he : ‖e‖ = 1) (horth : ∀ z, ⟪e,T z⟫_ℝ = 0)
    (L : (ℝ × E) ≃L[ℝ] V) (hL : ∀ t z, L (t,z) = t • e + T z)
    (g : E → E) (Dg : E → E →L[ℝ] E) {U : Set E}
    (hU : MeasurableSet U) (hg : InjOn g U)
    (hD : ∀ x ∈ U, HasFDerivWithinAt g (Dg x) U x)
    (phase : sphere (0 : V) 1 → ℝ) (hodd : ∀ w, phase (morseAntipode w) = -phase w)
    (a : sphere (0 : V) 1 → ℂ) (A : E → ℂ) (v s freq : ℝ)
    (hphase : ∀ x ∈ U, phase (gnomonicSphereChart e T he horth (g x)) = v + s * ‖x‖ ^ 2 / 2)
    (hA : ∀ x ∈ U, A x = gnomonicMorseDensity (Module.finrank ℝ V) g Dg x •
      a (morseAntipode (gnomonicSphereChart e T he horth (g x))))
    (hA0 : ∀ x ∉ U, A x = 0) :
    (∫ w in (gnomonicSphereChart (-e) (reflectedMorseFrame T) (by simpa using he)
      (reflectedMorseFrame_orth e T horth)) '' (g '' U),
      a w * realPhaseExp freq (phase w) ∂(volume : Measure V).toSphere) =
      realPhaseExp freq (-v) *
        ∫ x : E, A x * gaussianWeight ((((freq * s) / 2 : ℝ) : ℂ) * Complex.I) x := by
  let L' := L.trans (ContinuousLinearEquiv.neg ℝ : V ≃L[ℝ] V)
  have hL' (t : ℝ) (z : E) : L' (t,z) = t • (-e) + reflectedMorseFrame T z := by
    change -(L (t,z)) = _
    rw [hL]
    rw [smul_neg, reflectedMorseFrame_apply]
    abel
  have hh := gnomonic_morse_integral_eq (-e) (reflectedMorseFrame T) (by simpa using he)
    (reflectedMorseFrame_orth e T horth) L' hL' g Dg hU hg hD phase a A (-v) (-s) freq
    (fun x hx => reflectedMorse_phase e T he horth phase hodd (g x) x v s (hphase x hx))
    (fun x hx => by rw [gnomonicSphereChart_reflected e T he horth]; exact hA x hx) hA0
  simpa only [mul_neg, neg_neg] using hh

/-- The angular measure pullback is unchanged by reflecting both axes. -/
theorem reflectedMorse_comap_eq
    (e : V) (T : E →ₗᵢ[ℝ] V) (he : ‖e‖ = 1) (horth : ∀ z, ⟪e,T z⟫_ℝ = 0)
    (L : (ℝ × E) ≃L[ℝ] V) (hL : ∀ t z, L (t,z) = t • e + T z) :
    (volume : Measure V).toSphere.comap
      (gnomonicSphereChart (-e) (reflectedMorseFrame T) (by simpa using he)
        (reflectedMorseFrame_orth e T horth)) =
      (volume : Measure V).toSphere.comap (gnomonicSphereChart e T he horth) := by
  let L' := L.trans (ContinuousLinearEquiv.neg ℝ : V ≃L[ℝ] V)
  have hL' (t : ℝ) (z : E) : L' (t,z) = t • (-e) + reflectedMorseFrame T z := by
    change -(L (t,z)) = _
    rw [hL]
    rw [smul_neg, reflectedMorseFrame_apply]
    abel
  rw [comap_toSphere_gnomonicSphereChart (-e) (reflectedMorseFrame T)
    (by simpa using he) (reflectedMorseFrame_orth e T horth) L' hL',
    comap_toSphere_gnomonicSphereChart e T he horth L hL]

/-- Smoke check: on opposite points, this non-even symbol has real
parts ±1 and the same imaginary part 1. Reflection is not conjugation. -/
theorem morseAntipode_complex_symbol_smoke :
    let w : sphere (0 : ℝ) 1 := ⟨1, by simp [mem_sphere]⟩
    let b : sphere (0 : ℝ) 1 → ℂ := fun x => (x.1 : ℂ) + Complex.I
    b (morseAntipode w) ≠ star (b w) := by
  dsimp [morseAntipode]
  intro h
  have hz := congrArg Complex.re h
  norm_num [Complex.star_def] at hz

end Falconer
