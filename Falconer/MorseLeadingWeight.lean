import Falconer.GnomonicMorseIntegral
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! The positive geometric multiplier in the leading coefficient has a
uniform lower bound on compact parameter sets; both signs have the same
Gaussian normalization. -/

open Set
open scoped ContDiff BigOperators
namespace Falconer
set_option linter.unusedSectionVars false

variable {P E : Type*} [TopologicalSpace P] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]

/-- The determinant on continuous linear endomorphisms is a finite smooth
polynomial, using a fixed basis rather than a moving diagonalization. -/
theorem contDiff_morse_det :
    ContDiff ℝ ∞ (fun f : E →L[ℝ] E => f.det) := by
  classical
  let b := Module.finBasis ℝ E
  change ContDiff ℝ ∞ (fun f : E →L[ℝ] E => LinearMap.det f.toLinearMap)
  simp_rw [← LinearMap.det_toMatrix b, Matrix.det_apply']
  apply ContDiff.sum
  intro σ _
  apply contDiff_const.mul
  apply contDiff_prod
  intro i _
  rw [show (fun x : E →L[ℝ] E => LinearMap.toMatrix b b x.toLinearMap (σ i) i) =
      fun x => b.coord (σ i) (x (b i)) by
    funext x
    rw [LinearMap.toMatrix_apply]; rfl]
  exact ((b.coord (σ i)).toContinuousLinearMap).contDiff.comp
    ((ContinuousLinearMap.apply ℝ E (b i)).contDiff)

theorem contDiffOn_morse_abs_det {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {U : Set X} {D : X → E →L[ℝ] E} (hD : ContDiffOn ℝ ∞ D U)
    (hn : ∀ x ∈ U, (D x).det ≠ 0) :
    ContDiffOn ℝ ∞ (fun x => |(D x).det|) U :=
  (contDiff_morse_det.comp_contDiffOn hD).abs hn

/-- Smoothness of the full density on a nonsingular chart collar. -/
theorem contDiffOn_morse_chart_density {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] {U : Set X} (d : ℕ) {G : X → E} {D : X → E →L[ℝ] E}
    (hG : ContDiffOn ℝ ∞ G U) (hD : ContDiffOn ℝ ∞ D U)
    (hn : ∀ x ∈ U, (D x).det ≠ 0) :
    ContDiffOn ℝ ∞ (fun x => |(D x).det| * ((Real.sqrt (1 + ‖G x‖ ^ 2))⁻¹ ^ d)) U := by
  have h : ContDiffOn ℝ ∞ (fun x => 1 + ‖G x‖ ^ 2) U :=
    contDiffOn_const.add ((contDiff_norm_sq ℝ).comp_contDiffOn hG)
  have hp (x : X) : 0 < 1 + ‖G x‖ ^ 2 := by positivity
  exact (contDiffOn_morse_abs_det hD hn).mul
    (((h.sqrt (fun x _ => (hp x).ne')).inv
      (fun x _ => (Real.sqrt_pos.2 (hp x)).ne')).pow d)

theorem gnomonicMorseWeight_uniform_pos {K : Set P} (hK : IsCompact K)
    (d : ℕ) (g : P → E → E) (Dg : P → E → E →L[ℝ] E)
    (hg : ContinuousOn (fun p => g p 0) K)
    (hD : ContinuousOn (fun p => Dg p 0) K)
    (hn : ∀ p ∈ K, (Dg p 0).det ≠ 0) :
    ∃ c > (0 : ℝ), ∀ p ∈ K, c ≤ gnomonicMorseDensity d (g p) (Dg p) 0 := by
  have hC : ContinuousOn (fun p => gnomonicMorseDensity d (g p) (Dg p) 0) K := by
    unfold gnomonicMorseDensity
    exact (ContinuousLinearMap.continuous_det.comp_continuousOn hD).abs.mul ((((continuousOn_const.add (hg.norm.pow 2)).sqrt).inv₀
      (fun p _ => (Real.sqrt_pos.2 (by positivity)).ne')).pow d)
  by_cases hne : K.Nonempty
  · obtain ⟨p, hp, hmin⟩ := hK.exists_isMinOn hne hC
    exact ⟨_, gnomonicMorseDensity_pos (hn p hp), fun q hq => hmin hq⟩
  · exact ⟨1, zero_lt_one, fun p hp => (hne ⟨p,hp⟩).elim⟩

noncomputable def morseNormalizedGaussian (E : Type*) [AddCommGroup E] [Module ℝ E]
    (s : ℝ) : ℂ :=
  ((Real.pi : ℂ) / (((-s / 2 : ℝ) : ℂ) * Complex.I)) ^ (Module.finrank ℝ E / 2 : ℂ)

theorem norm_morseNormalizedGaussian {s : ℝ} (hs : |s| = 1) :
    ‖morseNormalizedGaussian E s‖ = (2 * Real.pi) ^ ((Module.finrank ℝ E : ℝ) / 2) := by
  unfold morseNormalizedGaussian
  rw [gaussian_kernel_prefactor_norm, abs_div, abs_neg, hs, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
  congr 1
  ring

/-- Restoring the positive physical frequency multiplies the modulus
of the normalized coefficient by the exact half-dimensional power. -/
theorem norm_morseGaussian_frequency {s freq : ℝ} (hs : |s| = 1) (hf : 0 < freq) :
    ‖((Real.pi : ℂ) / (((-(freq * s) / 2 : ℝ) : ℂ) * Complex.I)) ^
      (Module.finrank ℝ E / 2 : ℂ)‖ =
      ‖morseNormalizedGaussian E s‖ * freq ^ (-((Module.finrank ℝ E : ℝ) / 2)) := by
  rw [gaussian_kernel_prefactor_norm, norm_morseNormalizedGaussian hs,
    abs_div, abs_neg, abs_mul, abs_of_pos hf, hs, mul_one,
    abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
  have hdiv : Real.pi / (freq / 2) = (2 * Real.pi) / freq := by ring
  rw [hdiv, Real.div_rpow (by positivity) hf.le, Real.rpow_neg hf.le, div_eq_mul_inv]

theorem gnomonicMorseLeading_uniform_pos {K : Set P} (hK : IsCompact K)
    (d : ℕ) (g : P → E → E) (Dg : P → E → E →L[ℝ] E)
    (hg : ContinuousOn (fun p => g p 0) K)
    (hD : ContinuousOn (fun p => Dg p 0) K)
    (hn : ∀ p ∈ K, (Dg p 0).det ≠ 0) :
    ∃ c > (0 : ℝ), ∀ p ∈ K, ∀ s : ℝ, |s| = 1 →
      c ≤ ‖morseNormalizedGaussian E s * (gnomonicMorseDensity d (g p) (Dg p) 0 : ℂ)‖ := by
  obtain ⟨b, hb, hbound⟩ := gnomonicMorseWeight_uniform_pos hK d g Dg hg hD hn
  let C := (2 * Real.pi) ^ ((Module.finrank ℝ E : ℝ) / 2)
  have hC : 0 < C := Real.rpow_pos_of_pos (by positivity) _
  refine ⟨C * b, mul_pos hC hb, fun p hp s hs => ?_⟩
  rw [norm_mul, norm_morseNormalizedGaussian hs, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (gnomonicMorseDensity_pos (hn p hp))]
  exact mul_le_mul_of_nonneg_left (hbound p hp) hC.le

end Falconer
