import Falconer.FourierJets

/-! Evaluation of the Gaussian trace by finite directional words, and the
signed coefficient after substituting the actual quadratic frequency. -/

open MeasureTheory
open scoped ContDiff Nat SchwartzMap FourierTransform

namespace Falconer
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

noncomputable def gaussianDirectionWord (f : V → ℂ) :
    (n : ℕ) → (Fin n → V) → V → ℂ
  | 0, _ => f
  | n+1, v => fun x => fderiv ℝ (gaussianDirectionWord f n (Fin.tail v)) x (v 0)

theorem gaussianDirectionWord_eq_jet {f : V → ℂ} (hf : ContDiff ℝ ∞ f)
    (n : ℕ) (v : Fin n → V) (x : V) :
    gaussianDirectionWord f n v x = iteratedFDeriv ℝ n f x v := by
  induction n generalizing x with
  | zero => simp [gaussianDirectionWord]
  | succ n ih =>
    rw [gaussianDirectionWord, iteratedFDeriv_succ_apply_left]
    have he : gaussianDirectionWord f n (Fin.tail v) =
        (ContinuousMultilinearMap.apply ℝ (fun _ : Fin n => V) ℂ (Fin.tail v)) ∘
          iteratedFDeriv ℝ n f := funext fun a => ih (Fin.tail v) a
    rw [he]
    have hd : DifferentiableAt ℝ (iteratedFDeriv ℝ n f) x :=
      (hf.differentiable_iteratedFDeriv (by exact_mod_cast (show (n : ℕ∞) < ⊤ from ENat.coe_lt_top n))).differentiableAt
    exact congrArg (fun L : V →L[ℝ] ℂ => L (v 0))
      (((ContinuousMultilinearMap.apply ℝ (fun _ : Fin n => V) ℂ (Fin.tail v))
        |>.hasFDerivAt.comp x hd.hasFDerivAt).fderiv)

theorem gaussian_trace_coefficient_half_frequency (j : ℕ) {lam : ℝ} (hlam : lam ≠ 0) :
    (((j ! : ℂ)⁻¹ * (((Real.pi ^ 2 / (lam / 2) : ℝ) : ℂ) * Complex.I) ^ j) /
      (2 * (Real.pi : ℂ) * Complex.I) ^ (j+j)) =
      (j ! : ℂ)⁻¹ * (-Complex.I / (2 * (lam : ℂ))) ^ j := by
  have hp : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hl : (lam : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hlam
  rw [pow_add, ← mul_pow, mul_div_assoc, ← div_pow]
  congr 2
  push_cast
  field_simp [hl, hp, Complex.I_ne_zero]
  ring_nf
  rw [Complex.inv_I, neg_sq, Complex.I_sq]
  field_simp [hl, hp]
  ring


variable {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
  [FiniteDimensional ℝ U] [MeasurableSpace U] [BorelSpace U]
  {ι : Type*} [Fintype ι]

/-- The multiplier coefficients at half-frequency are finite directional
words of the amplitude, evaluated only at the stationary origin. Signed lam
is allowed, so this is valid for either definite Hessian orientation. -/
theorem gaussian_multiplier_integral_eq_words (f : 𝓢(U, ℂ))
    (b : OrthonormalBasis ι ℝ U) (n : ℕ) {lam : ℝ} (hlam : lam ≠ 0) :
    (∫ ξ : U, (𝓕 (f : U → ℂ)) ξ * imaginaryQuadraticTaylor n (Real.pi ^ 2 / (lam / 2)) ‖ξ‖) =
      ∑ j ∈ Finset.range (n + 1), ((j ! : ℂ)⁻¹ * (-Complex.I / (2 * (lam : ℂ))) ^ j) *
        ∑ σ : Fin j → ι, gaussianDirectionWord f (j+j) (repeatedBasisDirections b σ) 0 := by
  rw [quadratic_taylor_integral_eq_jet_trace f b n]
  simp_rw [gaussian_trace_coefficient_half_frequency _ hlam, gaussianDirectionWord_eq_jet (f.smooth ⊤)]

end Falconer
