import Falconer.GaussianMultiplier
import Mathlib.Analysis.Distribution.FourierSchwartz
import Mathlib.Analysis.Fourier.FourierTransformDeriv
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! The quadratic stationary-phase Fourier moments are finite jets at the
critical point. A repeated-direction trace suffices instead of a Laplacian API. -/

open MeasureTheory
open scoped ContDiff FourierTransform RealInnerProductSpace SchwartzMap BigOperators Nat

namespace Falconer
set_option linter.unusedSectionVars false

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

noncomputable def jetFrequencyIntegrand (f : 𝓢(V, ℂ)) (n : ℕ) (ξ : V) :=
  VectorFourier.fourierPowSMulRight (- (innerSL ℝ : V →L[ℝ] V →L[ℝ] ℝ))
    (𝓕 (f : V → ℂ)) ξ n

theorem integrable_jetFrequencyIntegrand (f : 𝓢(V, ℂ)) (n : ℕ) :
    Integrable (jetFrequencyIntegrand f n) := by
  let F := SchwartzMap.fourierTransformCLM ℂ f
  exact VectorFourier.integrable_fourierPowSMulRight (- (innerSL ℝ : V →L[ℝ] V →L[ℝ] ℝ))
    (F.integrable_pow_mul volume n) (F.integrable.aestronglyMeasurable)

theorem schwartz_jet_at_zero (f : 𝓢(V, ℂ)) (n : ℕ) (v : Fin n → V) :
    iteratedFDeriv ℝ n (f : V → ℂ) 0 v =
      ∫ ξ : V, jetFrequencyIntegrand f n ξ v := by
  have hcont (j : ℕ) : Continuous (iteratedFDeriv ℝ j (f : V → ℂ)) :=
    (f.smooth ⊤).continuous_iteratedFDeriv (m := j)
      (WithTop.coe_le_coe.mpr (show (j : ℕ∞) ≤ ⊤ from le_top))
  have hD (j : ℕ) : Integrable (iteratedFDeriv ℝ j (f : V → ℂ)) := by
    apply Integrable.mono' (f.integrable_pow_mul_iteratedFDeriv volume 0 j)
    · exact (hcont j).aestronglyMeasurable
    · exact Filter.Eventually.of_forall (fun x => by simp)
  have hFT : 𝓕 (iteratedFDeriv ℝ n (f : V → ℂ)) = jetFrequencyIntegrand f n :=
    Real.fourierIntegral_iteratedFDeriv (N := ⊤) (f.smooth ⊤) (fun j _ => hD j) (by simp)
  have hInv := (hcont n).fourier_inversion (hD n)
    (by rw [hFT]; exact integrable_jetFrequencyIntegrand f n)
  have hh := congrFun hInv (0 : V)
  rw [hFT, Real.fourierIntegralInv_eq'] at hh
  simp only [inner_zero_right, mul_zero, Complex.ofReal_zero, zero_mul, Complex.exp_zero,
    one_smul] at hh
  rw [← hh, ContinuousMultilinearMap.integral_apply (integrable_jetFrequencyIntegrand f n)]

variable {ι : Type*} [Fintype ι]

noncomputable def repeatedBasisDirections (b : OrthonormalBasis ι ℝ V)
    {j : ℕ} (σ : Fin j → ι) : Fin (j + j) → V :=
  Fin.append (fun i => b (σ i)) (fun i => b (σ i))

/-- The sum of the directional Fourier polynomials over paired basis
directions is the radial Fourier multiplier. -/
theorem sum_repeated_basis_products (b : OrthonormalBasis ι ℝ V) (j : ℕ) (ξ : V) :
    (∑ σ : Fin j → ι, ∏ k : Fin (j + j), -⟪ξ, repeatedBasisDirections b σ k⟫) =
      ‖ξ‖ ^ (j + j) := by
  classical
  calc
    _ = ∑ σ : Fin j → ι, ∏ k : Fin j, ⟪b (σ k), ξ⟫ ^ 2 := by
      apply Finset.sum_congr rfl
      intro σ _
      rw [Fin.prod_univ_add]
      simp only [repeatedBasisDirections, Fin.append_left, Fin.append_right]
      rw [← Finset.prod_mul_distrib]
      apply Finset.prod_congr rfl
      intro k _
      rw [real_inner_comm ξ (b (σ k))]
      ring
    _ = (∑ i : ι, ⟪b i, ξ⟫ ^ 2) ^ j :=
      (Fintype.sum_pow (fun i : ι => (⟪b i, ξ⟫ : ℝ) ^ 2) j).symm
    _ = (‖ξ‖ ^ 2) ^ j := by
      have hparseval : (∑ i : ι, ⟪b i, ξ⟫ ^ 2) = ‖ξ‖ ^ 2 := by
        simpa only [Real.norm_eq_abs, sq_abs] using b.sum_sq_norm_inner ξ
      exact congrArg (fun x : ℝ => x ^ j) hparseval
    _ = _ := by rw [← pow_mul, two_mul]

/-- Fourier moment identity with the coefficient of the quadratic Taylor
expansion expressed as a finite repeated-direction angular jet. -/
theorem schwartz_radial_moment_eq_jet_trace (f : 𝓢(V, ℂ))
    (b : OrthonormalBasis ι ℝ V) (j : ℕ) :
    (∑ σ : Fin j → ι, iteratedFDeriv ℝ (j + j) (f : V → ℂ) 0
        (repeatedBasisDirections b σ)) =
      (2 * (Real.pi : ℂ) * Complex.I) ^ (j + j) *
        (∫ ξ : V, (𝓕 (f : V → ℂ)) ξ * (‖ξ‖ : ℂ) ^ (j + j)) := by
  classical
  simp_rw [schwartz_jet_at_zero]
  rw [← integral_finset_sum]
  · rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [] with ξ
    simp only [jetFrequencyIntegrand, VectorFourier.fourierPowSMulRight_apply,
      ContinuousLinearMap.neg_apply, innerSL_apply, Complex.real_smul, smul_eq_mul]
    simp_rw [← mul_assoc]
    rw [← Finset.sum_mul, ← Finset.mul_sum, ← Complex.ofReal_sum,
      sum_repeated_basis_products]
    push_cast
    rw [neg_pow, show (-1 : ℂ) ^ (j + j) = 1 by rw [← two_mul, pow_mul]; norm_num,
      one_mul]
    ring
  · intro σ _
    exact (ContinuousMultilinearMap.apply ℝ (fun _ : Fin (j+j) => V) ℂ
      (repeatedBasisDirections b σ)).integrable_comp (integrable_jetFrequencyIntegrand f (j+j))

/-- Replace the full truncated quadratic multiplier integral by local jets,
with exactly the coefficients in the checked stationary-phase expansion. -/
theorem quadratic_taylor_integral_eq_jet_trace (f : 𝓢(V, ℂ))
    (b : OrthonormalBasis ι ℝ V) (n : ℕ) (c : ℝ) :
    (∫ ξ : V, (𝓕 (f : V → ℂ)) ξ * imaginaryQuadraticTaylor n c ‖ξ‖) =
      ∑ j ∈ Finset.range (n + 1),
        (((j ! : ℂ)⁻¹ * ((c : ℂ) * Complex.I) ^ j) /
          (2 * (Real.pi : ℂ) * Complex.I) ^ (j + j)) *
        (∑ σ : Fin j → ι, iteratedFDeriv ℝ (j + j) (f : V → ℂ) 0
          (repeatedBasisDirections b σ)) := by
  classical
  let F := SchwartzMap.fourierTransformCLM ℂ f
  let w (j : ℕ) : ℂ := (j ! : ℂ)⁻¹ * ((c : ℂ) * Complex.I) ^ j
  have hI (j : ℕ) : Integrable (fun ξ : V =>
      w j * ((𝓕 (f : V → ℂ)) ξ * (‖ξ‖ : ℂ) ^ (j + j))) := by
    apply Integrable.const_mul
    exact (F.integrable_pow_mul volume (j+j)).mono'
      (by
        change AEStronglyMeasurable (fun ξ : V => F ξ * (‖ξ‖ : ℂ) ^ (j+j)) volume
        exact (F.continuous.mul ((Complex.continuous_ofReal.comp continuous_norm).pow _)).aestronglyMeasurable)
      (Filter.Eventually.of_forall (fun ξ => by
        change ‖F ξ * (‖ξ‖ : ℂ) ^ (j+j)‖ ≤ ‖ξ‖ ^ (j+j) * ‖F ξ‖
        simp [norm_mul, norm_pow, mul_comm]))
  have he (ξ : V) : (𝓕 (f : V → ℂ)) ξ * imaginaryQuadraticTaylor n c ‖ξ‖ =
      ∑ j ∈ Finset.range (n + 1), w j * ((𝓕 (f : V → ℂ)) ξ * (‖ξ‖ : ℂ) ^ (j+j)) := by
    rw [imaginaryQuadraticTaylor, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [Complex.real_smul]
    push_cast
    dsimp [w]
    rw [← two_mul, pow_mul]
    ring
  simp_rw [he]
  rw [integral_finset_sum _ (fun j _ => hI j)]
  apply Finset.sum_congr rfl
  intro j _
  rw [integral_const_mul, schwartz_radial_moment_eq_jet_trace f b j]
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hz : (2 * (Real.pi : ℂ) * Complex.I) ^ (j+j) ≠ 0 :=
    pow_ne_zero _ (mul_ne_zero (mul_ne_zero (by norm_num) hpi) Complex.I_ne_zero)
  have hfac : (j ! : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero j
  dsimp [w]
  field_simp [hfac, hz, hpi, Complex.I_ne_zero]; ring

end Falconer
