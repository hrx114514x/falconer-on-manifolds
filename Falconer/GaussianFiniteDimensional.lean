import Falconer.GaussianMultiplier
import Mathlib.Analysis.Distribution.FourierSchwartz

/-! Definite quadratic stationary phase in finite dimension, using the
Fourier convention of Mathlib. The phase is already in quadratic coordinates;
the geometric chart, Jacobian estimates and uniform jet bounds are separate. -/

open Filter Set MeasureTheory
open scoped FourierTransform Topology RealInnerProductSpace SchwartzMap Nat

namespace Falconer

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

noncomputable def gaussianWeight (b : ℂ) (x : V) : ℂ :=
  Complex.exp (-b * (‖x‖ : ℂ) ^ 2)

noncomputable def gaussianKernel (V : Type*) [AddCommGroup V] [Module ℝ V]
    (b : ℂ) (ρ : ℝ) : ℂ :=
  ((Real.pi : ℂ) / b) ^ (Module.finrank ℝ V / 2 : ℂ) *
    Complex.exp (-((Real.pi : ℂ) * (ρ : ℂ)) ^ 2 / b)

/-- Fourier inversion and Fubini for the damped finite-dimensional Gaussian. -/
theorem damped_gaussian_pairing_fd {b : ℂ} (hb : 0 < b.re) {f : V → ℂ}
    (hc : Continuous f) (hf : Integrable f) (hF : Integrable (𝓕 f)) :
    (∫ x : V, f x * gaussianWeight b x) =
      ∫ ξ : V, (𝓕 f) ξ * gaussianKernel V b ‖ξ‖ := by
  let W : V → ℂ := gaussianWeight b
  let P (x ξ : V) := Complex.exp (((2 * Real.pi * (@inner ℝ V _ ξ x) : ℝ) : ℂ) * Complex.I)
  have hW : Integrable W := by
    change Integrable (fun x : V => Complex.exp (-b * (‖x‖ : ℂ)^2))
    simpa only [zero_mul, add_zero, neg_mul] using
      (GaussianFourier.integrable_cexp_neg_mul_sq_norm_add hb 0 (0 : V))
  have hP : Continuous (fun z : V × V => P z.1 z.2) := by
    dsimp [P]
    fun_prop
  have hPn (x ξ : V) : ‖P x ξ‖ ≤ 1 := by simp only [P, Complex.norm_exp_ofReal_mul_I, le_refl]
  have hI (x : V) : f x = ∫ ξ : V, P x ξ * (𝓕 f) ξ := by
    calc
      f x = 𝓕⁻ (𝓕 f) x := (congrFun (hc.fourier_inversion hf hF) x).symm
      _ = _ := by simp [Real.fourierIntegralInv_eq', P, smul_eq_mul]
  have hprod : Integrable (Function.uncurry
      (fun x ξ : V => P x ξ * (W x * (𝓕 f) ξ))) (volume.prod volume) :=
    (hW.mul_prod hF).bdd_mul hP.aestronglyMeasurable ⟨1, fun z => hPn z.1 z.2⟩
  calc
    _ = ∫ x : V, ∫ ξ : V, P x ξ * (W x * (𝓕 f) ξ) := by
      apply integral_congr_ae
      filter_upwards [] with x
      rw [hI x, ← integral_mul_const]
      apply integral_congr_ae
      filter_upwards [] with ξ
      ring
    _ = ∫ ξ : V, ∫ x : V, P x ξ * (W x * (𝓕 f) ξ) := integral_integral_swap hprod
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [] with ξ
      simp_rw [← mul_assoc, integral_mul_const]
      have hG : (∫ x : V, P x ξ * W x) = gaussianKernel V b ‖ξ‖ := by
        have he := fourierIntegral_gaussian_innerProductSpace hb (-ξ)
        rw [Real.fourierIntegral_eq'] at he
        simpa [P, W, gaussianWeight, gaussianKernel, real_inner_comm, smul_eq_mul,
          Complex.ofReal_mul, mul_pow, mul_comm, mul_left_comm, mul_assoc] using he
      rw [hG, mul_comm]

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
/-- The damped frequency multiplier is bounded uniformly up to zero
damping along a nonzero imaginary parameter. -/
theorem gaussian_kernel_norm_le {r ε t : ℝ} (hr : r ≠ 0) (hε : 0 ≤ ε) :
    ‖gaussianKernel V ((r : ℂ) * Complex.I + (ε : ℂ)) t‖ ≤
      (Real.pi / |r|) ^ ((Module.finrank ℝ V : ℝ) / 2) := by
  let b : ℂ := (r : ℂ) * Complex.I + (ε : ℂ)
  have hbr : b.re = ε := by simp [b]
  have hbi : b.im = r := by simp [b]
  have hbound : |r| ≤ ‖b‖ := by simpa only [hbi] using Complex.abs_im_le_norm b
  have hpow :
      ‖((Real.pi : ℂ) / b) ^ (Module.finrank ℝ V / 2 : ℂ)‖ ≤ (Real.pi / |r|) ^ ((Module.finrank ℝ V : ℝ) / 2) := by
    have he : ‖((Real.pi : ℂ) / b) ^ (Module.finrank ℝ V / 2 : ℂ)‖ =
        ‖(Real.pi : ℂ) / b‖ ^ ((Module.finrank ℝ V : ℝ) / 2) := by
      simpa only [Complex.ofReal_div, Complex.ofReal_natCast, Complex.ofReal_ofNat] using
        Complex.norm_cpow_real ((Real.pi : ℂ) / b) ((Module.finrank ℝ V : ℝ) / 2)
    rw [he, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
    exact Real.rpow_le_rpow (by positivity)
      (div_le_div_of_nonneg_left Real.pi_pos.le (abs_pos.mpr hr) hbound) (by positivity)
  have hexp : ‖Complex.exp (-((Real.pi : ℂ) * (t : ℂ)) ^ 2 / b)‖ ≤ 1 := by
    rw [Complex.norm_exp, ← Real.exp_zero]
    apply Real.exp_le_exp.mpr
    rw [← Complex.ofReal_mul, ← Complex.ofReal_pow, ← Complex.ofReal_neg, Complex.div_re]
    simp only [Complex.ofReal_re, Complex.ofReal_im, zero_mul, zero_div, add_zero]
    apply div_nonpos_of_nonpos_of_nonneg _ (Complex.normSq_nonneg _)
    rw [hbr]
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg (Real.pi * t))) (by positivity)
  unfold gaussianKernel
  rw [norm_mul]
  exact (mul_le_mul_of_nonneg_left hexp (norm_nonneg _)).trans (by simpa using hpow)

/-- The quadratic Gaussian multiplier identity for an integrable continuous
amplitude with integrable Fourier transform, after removing Abel damping.
Both resulting integrals are absolutely integrable against their amplitudes. -/
theorem oscillatory_gaussian_pairing_fd {r : ℝ} (hr : r ≠ 0) {f : V → ℂ}
    (hc : Continuous f) (hf : Integrable f) (hF : Integrable (𝓕 f)) :
    (∫ x : V, f x * gaussianWeight ((r : ℂ) * Complex.I) x) =
      ∫ ξ : V, (𝓕 f) ξ * gaussianKernel V ((r : ℂ) * Complex.I) ‖ξ‖ := by
  let b (ε : ℝ) : ℂ := (r : ℂ) * Complex.I + (ε : ℂ)
  let L (ε : ℝ) (x : V) : ℂ := f x * Complex.exp (-(b ε) * (‖x‖ : ℂ) ^ 2)
  let M (ε : ℝ) (ξ : V) : ℂ := gaussianKernel V (b ε) ‖ξ‖
  let R (ε : ℝ) (ξ : V) : ℂ := (𝓕 f) ξ * M ε ξ
  have hb (ε : ℝ) : (b ε).re = ε := by simp [b]
  have hPos (ε : ℝ) : b ε ≠ 0 := by
    intro h
    exact hr (by simpa [b] using congrArg Complex.im h)
  have hleft :
      Tendsto (fun ε => ∫ x, L ε x) (𝓝[>] (0 : ℝ)) (𝓝 (∫ x, L 0 x)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun x => ‖f x‖) ?_ ?_ hf.norm ?_
    · apply Eventually.of_forall
      intro ε
      refine (hc.mul (Complex.continuous_exp.comp ?_)).aestronglyMeasurable
      exact continuous_const.mul ((Complex.continuous_ofReal.comp continuous_norm).pow 2)
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      apply Eventually.of_forall
      intro x
      have hE : ‖Complex.exp (-(b ε) * (‖x‖ : ℂ) ^ 2)‖ ≤ 1 := by
        rw [Complex.norm_exp, ← Real.exp_zero, ← Complex.ofReal_pow]
        apply Real.exp_le_exp.mpr
        simp only [Complex.mul_re, Complex.neg_re, Complex.ofReal_re, Complex.ofReal_im,
          mul_zero, sub_zero, hb]
        exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (show 0 < ε from hε).le) (sq_nonneg ‖x‖)
      simpa only [L, norm_mul, mul_one] using
        mul_le_mul_of_nonneg_left hE (norm_nonneg (f x))
    · apply Eventually.of_forall
      intro x
      have hcont : Continuous (fun ε => L ε x) := by
        dsimp [L, b]
        fun_prop
      exact (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
  have hright :
      Tendsto (fun ε => ∫ ξ, R ε ξ) (𝓝[>] (0 : ℝ)) (𝓝 (∫ ξ, R 0 ξ)) := by
    let B : ℝ := (Real.pi / |r|) ^ ((Module.finrank ℝ V : ℝ) / 2)
    refine tendsto_integral_filter_of_dominated_convergence (fun ξ => ‖(𝓕 f) ξ‖ * B)
      ?_ ?_ (hF.norm.mul_const B) ?_
    · apply Eventually.of_forall
      intro ε
      refine hF.aestronglyMeasurable.mul ?_
      apply Continuous.aestronglyMeasurable
      dsimp [M, gaussianKernel]
      refine continuous_const.mul (Complex.continuous_exp.comp ?_)
      exact ((continuous_const.mul (Complex.continuous_ofReal.comp continuous_norm)).pow 2).neg.div_const _
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      apply Eventually.of_forall
      intro ξ
      have hB := gaussian_kernel_norm_le (V := V) (t := ‖ξ‖) hr (show 0 < ε from hε).le
      exact (norm_mul _ _).le.trans (mul_le_mul_of_nonneg_left hB (norm_nonneg _))
    · apply Eventually.of_forall
      intro ξ
      have hB : Tendsto b (𝓝[>] (0 : ℝ)) (𝓝 (b 0)) :=
        ((continuous_const.add Complex.continuous_ofReal).tendsto 0).mono_left nhdsWithin_le_nhds
      have hSlit : ((Real.pi : ℂ) / b 0) ∈ Complex.slitPlane := by
        rw [Complex.mem_slitPlane_iff]
        right
        rw [Complex.div_im]
        simp only [Complex.ofReal_re, Complex.ofReal_im, zero_mul, zero_div, zero_sub, neg_ne_zero]
        have hi : (b 0).im = r := by simp [b]
        rw [hi]
        exact div_ne_zero (mul_ne_zero Real.pi_ne_zero hr) (Complex.normSq_pos.mpr (hPos 0)).ne'
      have hM : Tendsto (fun ε => M ε ξ) (𝓝[>] (0 : ℝ)) (𝓝 (M 0 ξ)) := by
        exact ((tendsto_const_nhds.div hB (hPos 0)).cpow tendsto_const_nhds hSlit).mul
          (Complex.continuous_exp.continuousAt.tendsto.comp
            (tendsto_const_nhds.div hB (hPos 0)))
      exact tendsto_const_nhds.mul hM
  have heq : (fun ε => ∫ x, L ε x) =ᶠ[𝓝[>] (0 : ℝ)] (fun ε => ∫ ξ, R ε ξ) := by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    exact damped_gaussian_pairing_fd (by simpa [hb] using (show 0 < ε from hε)) hc hf hF
  simpa [L, R, M, b, gaussianWeight] using tendsto_nhds_unique hleft (hright.congr' heq.symm)

/-- A Fourier moment bound controls the integrated multiplier Taylor error.
Neither cancellation nor a sign assumption on the complex amplitude is needed. -/
theorem imaginary_quadratic_multiplier_integral_error_fd
    (n : ℕ) (c : ℝ) {F : V → ℂ} (hF : Integrable F)
    (hMoment : Integrable (fun ξ : V => ‖F ξ‖ * (‖ξ‖ ^ 2) ^ (n + 1))) :
    ‖(∫ ξ : V, F ξ * Complex.exp (((c : ℂ) * Complex.I) * ((‖ξ‖ ^ 2 : ℝ) : ℂ))) -
      ∫ ξ : V, F ξ * imaginaryQuadraticTaylor n c (‖ξ‖)‖ ≤
    (|c| ^ (n + 1) / (n ! : ℝ)) *
      ∫ ξ : V, ‖F ξ‖ * (‖ξ‖ ^ 2) ^ (n + 1) := by
  let C : ℝ := |c| ^ (n + 1) / (n ! : ℝ)
  let W (ξ : V) : ℂ := Complex.exp (((c : ℂ) * Complex.I) * ((‖ξ‖ ^ 2 : ℝ) : ℂ))
  let T (ξ : V) : ℂ := imaginaryQuadraticTaylor n c (‖ξ‖)
  have hW : Continuous W := by dsimp [W]; fun_prop
  have hT : Continuous T := by
    unfold T imaginaryQuadraticTaylor
    apply continuous_finset_sum
    intro j _
    fun_prop
  have hw (ξ : V) : ‖W ξ‖ ≤ 1 := by
    dsimp [W]
    rw [mul_right_comm (c : ℂ) Complex.I (((‖ξ‖ ^ 2 : ℝ) : ℂ)),
      ← Complex.ofReal_mul, Complex.norm_exp_ofReal_mul_I]
  have h (ξ : V) : ‖F ξ * (W ξ - T ξ)‖ ≤ C * (‖F ξ‖ * (‖ξ‖ ^ 2) ^ (n + 1)) := by
    rw [norm_mul, ← mul_assoc, mul_comm C, mul_assoc]
    exact mul_le_mul_of_nonneg_left (imaginary_quadratic_taylor_pointwise n c ‖ξ‖) (norm_nonneg (F ξ))
  have hErr : Integrable (fun ξ => F ξ * (W ξ - T ξ)) :=
    (hMoment.const_mul C).mono'
      (hF.aestronglyMeasurable.mul ((hW.sub hT).aestronglyMeasurable))
      (Eventually.of_forall h)
  have hExp : Integrable (fun ξ => F ξ * W ξ) := by
    simpa only [mul_comm] using hF.bdd_mul hW.aestronglyMeasurable ⟨1, hw⟩
  have hPoly : Integrable (fun ξ => F ξ * T ξ) := by
    convert hExp.sub hErr using 1
    funext ξ
    dsimp only [Pi.sub_apply]
    ring
  change ‖(∫ ξ : V, F ξ * W ξ) - ∫ ξ : V, F ξ * T ξ‖ ≤ _
  rw [← integral_sub hExp hPoly]
  simp_rw [← mul_sub]
  calc
    _ ≤ ∫ ξ : V, ‖F ξ * (W ξ - T ξ)‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ ξ : V, C * (‖F ξ‖ * (‖ξ‖ ^ 2) ^ (n + 1)) :=
      integral_mono hErr.norm (hMoment.const_mul C) h
    _ = _ := integral_const_mul C _

/-- A finite-dimensional definite quadratic stationary-phase expansion with a weighted
Fourier-moment remainder. It is the flat, quadratic component of (A);
moving to uniform Morse coordinates and estimating the transformed amplitudes
are not part of this theorem. -/
theorem quadratic_stationary_phase_finite_dimensional
    (n : ℕ) {r : ℝ} (hr : r ≠ 0) {f : V → ℂ}
    (hc : Continuous f) (hf : Integrable f) (hF : Integrable (𝓕 f))
    (hMoment : Integrable (fun ξ : V => ‖(𝓕 f) ξ‖ * (‖ξ‖ ^ 2) ^ (n + 1))) :
    let C := ((Real.pi : ℂ) / ((r : ℂ) * Complex.I)) ^ (Module.finrank ℝ V / 2 : ℂ)
    let c := Real.pi ^ 2 / r
    ‖(∫ x : V, f x * gaussianWeight ((r : ℂ) * Complex.I) x) -
      C * (∫ ξ : V, (𝓕 f) ξ * imaginaryQuadraticTaylor n c (‖ξ‖))‖ ≤
      ‖C‖ * ((|c| ^ (n + 1) / (n ! : ℝ)) *
        ∫ ξ : V, ‖(𝓕 f) ξ‖ * (‖ξ‖ ^ 2) ^ (n + 1)) := by
  dsimp only
  let C := ((Real.pi : ℂ) / ((r : ℂ) * Complex.I)) ^ (Module.finrank ℝ V / 2 : ℂ)
  let c := Real.pi ^ 2 / r
  have hphase (ξ : V) :
      -((Real.pi : ℂ) * (‖ξ‖ : ℂ)) ^ 2 / ((r : ℂ) * Complex.I) =
        ((c : ℂ) * Complex.I) * ((‖ξ‖ ^ 2 : ℝ) : ℂ) := by
    rw [← div_div, Complex.div_I]
    dsimp [c]
    push_cast
    field_simp [Complex.ofReal_ne_zero.mpr hr]
    ring
  have h := oscillatory_gaussian_pairing_fd hr hc hf hF
  simp_rw [gaussianKernel, hphase] at h
  change (∫ x : V, f x * gaussianWeight ((r : ℂ) * Complex.I) x) =
      ∫ ξ : V, (𝓕 f) ξ * (C * Complex.exp (((c : ℂ) * Complex.I) * ((‖ξ‖ ^ 2 : ℝ) : ℂ))) at h
  have h' :
      (∫ ξ : V, (𝓕 f) ξ * (C * Complex.exp (((c : ℂ) * Complex.I) * ((‖ξ‖ ^ 2 : ℝ) : ℂ)))) =
      C * (∫ ξ : V, (𝓕 f) ξ * Complex.exp (((c : ℂ) * Complex.I) * ((‖ξ‖ ^ 2 : ℝ) : ℂ))) := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [] with ξ
    ring
  rw [h, h', ← mul_sub, norm_mul]
  exact mul_le_mul_of_nonneg_left
    (imaginary_quadratic_multiplier_integral_error_fd n c hF hMoment) (norm_nonneg C)

/-- Schwartz amplitudes supply the full weighted Fourier moment without
an extra integrability assumption. -/
theorem schwartz_fourier_moment_fd (f : 𝓢(V, ℂ)) (n : ℕ) :
    Integrable (fun ξ : V => ‖(𝓕 (f : V → ℂ)) ξ‖ * (‖ξ‖ ^ 2) ^ (n + 1)) := by
  let F := SchwartzMap.fourierTransformCLM ℂ f
  have h := F.integrable_pow_mul volume (2 * (n + 1))
  simpa only [F, SchwartzMap.fourierTransformCLM_apply, ← pow_mul, mul_comm] using h

/-- Convert uniform frequency bounds at powers zero and `k + dim + 1`
into a quantitative weighted Fourier moment bound. The exponent in the
integrable comparison kernel is chosen explicitly, not existentially. -/
theorem fd_weighted_moment_bound (k : ℕ) {F : V → ℂ} {C₀ C₁ : ℝ}
    (h₀ : ∀ ξ, ‖F ξ‖ ≤ C₀)
    (h₁ : ∀ ξ, ‖ξ‖ ^ (k + (Module.finrank ℝ V + 1)) * ‖F ξ‖ ≤ C₁) :
    (∫ ξ : V, ‖ξ‖ ^ k * ‖F ξ‖) ≤
      2 ^ (Module.finrank ℝ V + 1) * (C₀ + C₁) *
        ∫ ξ : V, (1 + ‖ξ‖) ^ (-((Module.finrank ℝ V + 1 : ℕ) : ℝ)) := by
  let l := Module.finrank ℝ V + 1
  have hi : Integrable (fun ξ : V => (1 + ‖ξ‖) ^ (-(l : ℝ))) := by
    apply integrable_one_add_norm
    dsimp [l]
    push_cast
    linarith
  change _ ≤ 2 ^ l * (C₀ + C₁) * _
  rw [← integral_const_mul]
  apply integral_mono_of_nonneg
  · filter_upwards with ξ using by positivity
  · exact hi.const_mul _
  · filter_upwards with ξ
    exact SchwartzMap.pow_mul_le_of_le_of_pow_mul_le (norm_nonneg _) (norm_nonneg _) (h₀ ξ) (h₁ ξ)

/-- Fourier moments of a Schwartz input are bounded by integrals of at most
`k + dim + 1` input derivatives. This is an explicit derivative budget for
the multiplier remainder, before changes of coordinates. -/
theorem schwartz_weighted_moment_derivative_bound_fd (f : 𝓢(V, ℂ)) (k : ℕ) :
    let l := Module.finrank ℝ V + 1
    let N := k + l
    (∫ ξ : V, ‖ξ‖ ^ k * ‖(𝓕 (f : V → ℂ)) ξ‖) ≤
      2 ^ l * ((∫ x : V, ‖f x‖) +
        2 ^ N * ∑ j ∈ Finset.range (N + 1), ∫ x : V, ‖iteratedFDeriv ℝ j f x‖) *
        ∫ ξ : V, (1 + ‖ξ‖) ^ (-(l : ℝ)) := by
  dsimp only
  let l := Module.finrank ℝ V + 1
  let N := k + l
  have hb (n : ℕ) (ξ : V) :=
    Real.pow_mul_norm_iteratedFDeriv_fourierIntegral_le
      (K := ⊤) (N := ⊤) (k := 0) (n := n)
      (f.smooth ⊤) (fun a b _ _ => f.integrable_pow_mul_iteratedFDeriv volume a b)
      (by simp) (by simp) ξ
  apply fd_weighted_moment_bound
  · intro ξ
    simpa using hb 0 ξ
  · intro ξ
    simpa [N, l, Finset.singleton_product] using hb N ξ

/-- The flat stationary-phase error for a Schwartz amplitude, expressed
using only (L^1) norms of input derivatives through (2(n+1)+d+1).
The definite sign is selected by the sign of the nonzero parameter `r`. -/
theorem quadratic_stationary_phase_schwartz_fd
    (f : 𝓢(V, ℂ)) (n : ℕ) {r : ℝ} (hr : r ≠ 0) :
    let C := ((Real.pi : ℂ) / ((r : ℂ) * Complex.I)) ^ (Module.finrank ℝ V / 2 : ℂ)
    let c := Real.pi ^ 2 / r
    let l := Module.finrank ℝ V + 1
    let N := 2 * (n + 1) + l
    ‖(∫ x : V, f x * gaussianWeight ((r : ℂ) * Complex.I) x) -
      C * (∫ ξ : V, (𝓕 (f : V → ℂ)) ξ * imaginaryQuadraticTaylor n c (‖ξ‖))‖ ≤
      ‖C‖ * (|c| ^ (n + 1) / (n ! : ℝ) *
        (2 ^ l * ((∫ x : V, ‖f x‖) +
          2 ^ N * ∑ j ∈ Finset.range (N + 1), ∫ x : V, ‖iteratedFDeriv ℝ j f x‖) *
          ∫ ξ : V, (1 + ‖ξ‖) ^ (-(l : ℝ)))) := by
  dsimp only
  have hF : Integrable (𝓕 (f : V → ℂ)) := by
    simpa only [SchwartzMap.fourierTransformCLM_apply] using
      (SchwartzMap.fourierTransformCLM ℂ f).integrable
  refine (quadratic_stationary_phase_finite_dimensional n hr f.continuous f.integrable hF
    (schwartz_fourier_moment_fd f n)).trans ?_
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  simpa only [← pow_mul, mul_comm] using schwartz_weighted_moment_derivative_bound_fd f (2 * (n + 1))

end Falconer
