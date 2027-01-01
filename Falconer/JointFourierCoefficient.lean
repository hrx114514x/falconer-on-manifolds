import Mathlib.Analysis.InnerProductSpace.Calculus
import Falconer.CompactParametricIntegral
import Falconer.FourierSeparation

/-! A fixed compact spatial support gives joint regularity in the parameter
and the Fourier frequency. -/

open MeasureTheory Set
open scoped FourierTransform RealInnerProductSpace ContDiff

namespace Falconer

variable {P V : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [ProperSpace P]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

theorem contDiff_joint_fourier_compact {f : P → V → ℂ} {K : Set V}
    (hK : IsCompact K) (n : ℕ) (hf : ContDiff ℝ n (Function.uncurry f))
    (hs : ∀ p x, x ∉ K → f p x = 0) :
    ContDiff ℝ n (fun p : P × V => (𝓕 (f p.1)) p.2) := by
  let g (p : P × V) (x : V) := endpointChar x (-p.2) * f p.1 x
  have hrep : (fun p : P × V => (𝓕 (f p.1)) p.2) = fun p => ∫ x in K, g p x := by
    funext p
    have hzero : ∀ x ∉ K, g p x = 0 := fun x hx => by simp [g, hs p.1 x hx]
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero hzero, Real.fourierIntegral_eq']
    simp only [g, endpointChar, inner_neg_right, mul_neg, neg_mul, smul_eq_mul]
  rw [hrep]
  letI : ProperSpace V := FiniteDimensional.proper ℝ V
  apply contDiff_compactIntegral (ν := volume) hK n (f := g)
  have hi : ContDiff ℝ n (fun q : (P × V) × V => ⟪q.2, -q.1.2⟫) :=
    contDiff_snd.inner ℝ ((contDiff_snd.comp contDiff_fst).neg)
  have hc : ContDiff ℝ n (fun q : (P × V) × V =>
      endpointChar q.2 (-q.1.2)) := by
    unfold endpointChar
    exact ((Complex.ofRealCLM.contDiff.comp (contDiff_const.mul hi)).mul contDiff_const).cexp
  exact hc.mul (hf.comp ((contDiff_fst.comp contDiff_fst).prodMk contDiff_snd))

theorem continuous_joint_separatedCoefficient {f : P → V → ℂ} {K : Set V}
    (hK : IsCompact K) (hf : Continuous (Function.uncurry f))
    (hs : ∀ p x, x ∉ K → f p x = 0) :
    Continuous (fun p : P × V => separatedCoefficient (f p.1) p.2) := by
  apply (contDiff_joint_fourier_compact hK 0 (contDiff_zero.mpr hf) hs).continuous.div
    (Complex.continuous_ofReal.comp (continuous_separationWeight.comp continuous_snd))
  exact fun p => Complex.ofReal_ne_zero.mpr (separationWeight_pos p.2).ne'

end Falconer
