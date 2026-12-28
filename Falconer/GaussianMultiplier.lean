import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Ring

/-!
# Oscillatory exponential multiplier remainders

This bounds the scalar Taylor expansion of the oscillatory multiplier used
after a Gaussian Fourier formula has been justified. It does not prove the
Gaussian Fourier formula or the parameter-dependent Morse coordinates.
-/

open Set
open scoped Nat

namespace Falconer

/-- All real-parameter derivatives of the unit imaginary wave. -/
theorem iteratedDeriv_imaginary_wave (n : ℕ) (c : ℂ) :
    (iteratedDeriv n fun x : ℝ => Complex.exp (c * (x : ℂ))) =
      fun x : ℝ => c ^ n * Complex.exp (c * (x : ℂ)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [iteratedDeriv_succ, ih]
    funext x
    have h := ((hasDerivAt_id x).ofReal_comp.const_mul c).cexp.const_mul (c ^ n)
    simp only [id_eq, Complex.ofReal_one, mul_one] at h
    rw [h.deriv]
    simp only [Complex.ofReal_one, mul_one, pow_succ]
    ring_nf

/-- Taylor remainder for an oscillatory multiplier at any nonnegative real
argument. The bound stays polynomial for large arguments, as needed under
the Fourier integral. -/
theorem imaginary_wave_taylor_remainder (n : ℕ) (r x : ℝ) (hx : 0 < x) :
    ‖Complex.exp (((r : ℂ) * Complex.I) * (x : ℂ)) -
      ∑ j ∈ Finset.range (n + 1), ((j ! : ℝ)⁻¹ * x ^ j) • (((r : ℂ) * Complex.I) ^ j)‖ ≤
      |r| ^ (n + 1) * x ^ (n + 1) / (n ! : ℝ) := by
  let c : ℂ := (r : ℂ) * Complex.I
  let f (t : ℝ) := Complex.exp (c * (t : ℂ))
  have hSmooth (j : ℕ) : ContDiff ℝ (j : WithTop ℕ∞) f := by
    exact (contDiff_const.mul Complex.ofRealCLM.contDiff).cexp
  have hD (j : ℕ) (t : ℝ) (ht : t ∈ Icc 0 x) :
      iteratedDerivWithin j f (Icc 0 x) t = c ^ j * f t := by
    rw [iteratedDerivWithin_eq_iteratedFDerivWithin,
      iteratedFDerivWithin_eq_iteratedFDeriv (uniqueDiffOn_Icc hx) (hSmooth j).contDiffAt ht,
      ← iteratedDeriv_eq_iteratedFDeriv]
    exact congrFun (iteratedDeriv_imaginary_wave j c) t
  have hunit (t : ℝ) : ‖f t‖ = 1 := by
    dsimp [f, c]
    rw [mul_right_comm (r : ℂ) Complex.I (t : ℂ), ← Complex.ofReal_mul,
      Complex.norm_exp_ofReal_mul_I]
  have hT : ‖f x - taylorWithinEval f n (Icc 0 x) 0 x‖ ≤
      |r| ^ (n + 1) * (x - 0) ^ (n + 1) / (n ! : ℝ) := by
    apply taylor_mean_remainder_bound hx.le
      (by exact_mod_cast (hSmooth (n + 1)).contDiffOn) (right_mem_Icc.mpr hx.le)
    intro y hy
    rw [hD _ _ hy, norm_mul, hunit, mul_one, norm_pow]
    simp [c, norm_mul, Complex.norm_real, Complex.norm_I, Real.norm_eq_abs]
  rw [taylor_within_apply] at hT
  have h0 : (0 : ℝ) ∈ Icc 0 x := left_mem_Icc.mpr hx.le
  simpa only [hD _ 0 h0, f, c, Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one,
    sub_zero] using hT

open Filter MeasureTheory
open scoped Topology

/-- The pointwise frequency limit of the Fourier integral of an Abel-damped
quadratic phase. The integral in this statement is for positive damping only:
the statement does not identify it with an undamped Lebesgue integral. -/
theorem gaussian_abel_fourier_limit
    {b : ℂ} (hb : b ≠ 0) (hre : b.re = 0)
    (hslit : ((Real.pi : ℂ) / b) ∈ Complex.slitPlane) (t : ℂ) :
    Tendsto
      (fun ε : ℝ => ∫ x : ℝ,
        Complex.exp (Complex.I * t * (x : ℂ)) *
          Complex.exp (-(b + (ε : ℂ)) * (x : ℂ) ^ 2))
      (𝓝[>] (0 : ℝ))
      (𝓝 (((Real.pi : ℂ) / b) ^ (1 / 2 : ℂ) * Complex.exp (-t ^ 2 / (4 * b)))) := by
  have hPar : Tendsto (fun ε : ℝ => b + (ε : ℂ)) (𝓝[>] (0 : ℝ)) (𝓝 b) := by
    exact ((continuous_const.add Complex.continuous_ofReal).tendsto' 0 b (by simp))
      |>.mono_left nhdsWithin_le_nhds
  have hBase : Tendsto (fun ε : ℝ => (Real.pi : ℂ) / (b + (ε : ℂ)))
      (𝓝[>] (0 : ℝ)) (𝓝 ((Real.pi : ℂ) / b)) :=
    tendsto_const_nhds.div hPar hb
  have hPow := hBase.cpow (tendsto_const_nhds (x := (1 / 2 : ℂ))) hslit
  have hArg : Tendsto (fun ε : ℝ => -t ^ 2 / (4 * (b + (ε : ℂ))))
      (𝓝[>] (0 : ℝ)) (𝓝 (-t ^ 2 / (4 * b))) :=
    tendsto_const_nhds.div (tendsto_const_nhds.mul hPar) (mul_ne_zero (by norm_num) hb)
  refine (hPow.mul (Complex.continuous_exp.continuousAt.tendsto.comp hArg)).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have hpos : 0 < (b + (ε : ℂ)).re := by simpa [hre] using (show 0 < ε from hε)
  exact (fourierIntegral_gaussian hpos t).symm

/-- For nonzero imaginary quadratic parameter the branch condition in the
Abel limit holds, since the limiting multiplier base has nonzero imaginary part. -/
theorem gaussian_abel_limit_imaginary_parameter
    {r : ℝ} (hr : r ≠ 0) (t : ℂ) :
    Tendsto
      (fun ε : ℝ => ∫ x : ℝ,
        Complex.exp (Complex.I * t * (x : ℂ)) *
          Complex.exp (-((r : ℂ) * Complex.I + (ε : ℂ)) * (x : ℂ) ^ 2))
      (𝓝[>] (0 : ℝ))
      (𝓝 (((Real.pi : ℂ) / ((r : ℂ) * Complex.I)) ^ (1 / 2 : ℂ) *
        Complex.exp (-t ^ 2 / (4 * ((r : ℂ) * Complex.I))))) := by
  have hb : (r : ℂ) * Complex.I ≠ 0 :=
    mul_ne_zero (Complex.ofReal_ne_zero.mpr hr) Complex.I_ne_zero
  refine gaussian_abel_fourier_limit hb (by simp) ?_ t
  rw [Complex.mem_slitPlane_iff]
  right
  rw [Complex.div_im]
  simp only [Complex.ofReal_im, Complex.ofReal_re, Complex.mul_I_im, zero_mul, zero_div, zero_sub,
    neg_ne_zero]
  exact div_ne_zero (mul_ne_zero Real.pi_ne_zero hr) ((Complex.normSq_pos.mpr hb).ne')

open scoped FourierTransform

/-- Pairing a damped Gaussian with an integrable continuous amplitude with
integrable Fourier transform. Fourier inversion and Fubini place the exact
Gaussian multiplier on the Fourier side. -/
theorem damped_gaussian_pairing {b : ℂ} (hb : 0 < b.re) {f : ℝ → ℂ}
    (hc : Continuous f) (hf : Integrable f) (hF : Integrable (𝓕 f)) :
    (∫ x : ℝ, f x * Complex.exp (-b * (x : ℂ) ^ 2)) =
      ∫ ξ : ℝ, (𝓕 f) ξ * (((Real.pi : ℂ) / b) ^ (1 / 2 : ℂ) *
        Complex.exp (-((2 * Real.pi * ξ : ℝ) : ℂ) ^ 2 / (4 * b))) := by
  let W (x : ℝ) := Complex.exp (-b * (x : ℂ) ^ 2)
  let P (x ξ : ℝ) := Complex.exp (((2 * Real.pi * ξ : ℝ) : ℂ) * Complex.I * (x : ℂ))
  have hW : Integrable W := integrable_cexp_neg_mul_sq hb
  have hP : Continuous (fun z : ℝ × ℝ => P z.1 z.2) := by
    dsimp [P]
    fun_prop
  have hPn (x ξ : ℝ) : ‖P x ξ‖ ≤ 1 := by
    dsimp [P]
    rw [mul_right_comm (((2 * Real.pi * ξ : ℝ) : ℂ)) Complex.I (x : ℂ),
      ← Complex.ofReal_mul, Complex.norm_exp_ofReal_mul_I]
  have hI (x : ℝ) : f x = ∫ ξ : ℝ, P x ξ * (𝓕 f) ξ := by
    calc
      f x = 𝓕⁻ (𝓕 f) x := (congrFun (hc.fourier_inversion hf hF) x).symm
      _ = _ := ?_
    rw [Real.fourierIntegralInv_eq']
    apply integral_congr_ae
    filter_upwards [] with ξ
    rw [smul_eq_mul, RCLike.inner_apply]
    simp only [starRingEnd_apply, star_trivial]
    dsimp only [P]
    congr 2
    push_cast
    ring_nf
  have hprod : Integrable (Function.uncurry
      (fun x ξ : ℝ => P x ξ * (W x * (𝓕 f) ξ))) (volume.prod volume) :=
    (hW.mul_prod hF).bdd_mul hP.aestronglyMeasurable ⟨1, fun z => hPn z.1 z.2⟩
  calc
    _ = ∫ x : ℝ, ∫ ξ : ℝ, P x ξ * (W x * (𝓕 f) ξ) := by
      apply integral_congr_ae
      filter_upwards [] with x
      rw [hI x, ← integral_mul_const]
      apply integral_congr_ae
      filter_upwards [] with ξ
      ring
    _ = ∫ ξ : ℝ, ∫ x : ℝ, P x ξ * (W x * (𝓕 f) ξ) :=
      integral_integral_swap hprod
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [] with ξ
      simp_rw [← mul_assoc, integral_mul_const]
      have hG : (∫ x : ℝ, P x ξ * W x) =
          ((Real.pi : ℂ) / b) ^ (1 / 2 : ℂ) *
            Complex.exp (-((2 * Real.pi * ξ : ℝ) : ℂ) ^ 2 / (4 * b)) := by
        simpa only [P, W, mul_comm Complex.I] using
          (fourierIntegral_gaussian hb (((2 * Real.pi * ξ : ℝ) : ℂ)))
      rw [hG]
      ring

/-- The damped frequency multiplier is bounded uniformly up to zero
damping along a nonzero imaginary parameter. -/
theorem gaussian_multiplier_norm_le {r ε t : ℝ} (hr : r ≠ 0) (hε : 0 ≤ ε) :
    ‖((Real.pi : ℂ) / ((r : ℂ) * Complex.I + (ε : ℂ))) ^ (1 / 2 : ℂ) *
        Complex.exp (-(t : ℂ) ^ 2 / (4 * ((r : ℂ) * Complex.I + (ε : ℂ))))‖ ≤
      (Real.pi / |r|) ^ (1 / 2 : ℝ) := by
  let b : ℂ := (r : ℂ) * Complex.I + (ε : ℂ)
  have hbr : b.re = ε := by simp [b]
  have hbi : b.im = r := by simp [b]
  have hbound : |r| ≤ ‖b‖ := by simpa only [hbi] using Complex.abs_im_le_norm b
  have hpow :
      ‖((Real.pi : ℂ) / b) ^ (1 / 2 : ℂ)‖ ≤ (Real.pi / |r|) ^ (1 / 2 : ℝ) := by
    rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num,
      Complex.norm_cpow_real, norm_div, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos Real.pi_pos]
    exact Real.rpow_le_rpow (by positivity)
      (div_le_div_of_nonneg_left Real.pi_pos.le (abs_pos.mpr hr) hbound) (by norm_num)
  have hexp : ‖Complex.exp (-(t : ℂ) ^ 2 / (4 * b))‖ ≤ 1 := by
    rw [Complex.norm_exp, ← Real.exp_zero]
    apply Real.exp_le_exp.mpr
    rw [← Complex.ofReal_pow, ← Complex.ofReal_neg, Complex.div_re]
    simp only [Complex.ofReal_re, Complex.ofReal_im, zero_mul, zero_div, add_zero]
    apply div_nonpos_of_nonpos_of_nonneg _ (Complex.normSq_nonneg _)
    rw [show (4 : ℂ) = ((4 : ℝ) : ℂ) by norm_num, Complex.mul_re]
    simp only [Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, hbr]
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg t)) (by positivity)
  change ‖_ * _‖ ≤ _
  rw [norm_mul]
  exact (mul_le_mul_of_nonneg_left hexp (norm_nonneg _)).trans (by simpa using hpow)

/-- The quadratic Gaussian multiplier identity for an integrable continuous
amplitude with integrable Fourier transform, after removing Abel damping.
Both resulting integrals are absolutely integrable against their amplitudes. -/
theorem oscillatory_gaussian_pairing {r : ℝ} (hr : r ≠ 0) {f : ℝ → ℂ}
    (hc : Continuous f) (hf : Integrable f) (hF : Integrable (𝓕 f)) :
    (∫ x : ℝ, f x * Complex.exp (-((r : ℂ) * Complex.I) * (x : ℂ) ^ 2)) =
      ∫ ξ : ℝ, (𝓕 f) ξ * (((Real.pi : ℂ) / ((r : ℂ) * Complex.I)) ^ (1 / 2 : ℂ) *
        Complex.exp (-((2 * Real.pi * ξ : ℝ) : ℂ) ^ 2 / (4 * ((r : ℂ) * Complex.I)))) := by
  let b (ε : ℝ) : ℂ := (r : ℂ) * Complex.I + (ε : ℂ)
  let L (ε x : ℝ) : ℂ := f x * Complex.exp (-(b ε) * (x : ℂ) ^ 2)
  let M (ε ξ : ℝ) : ℂ := ((Real.pi : ℂ) / b ε) ^ (1 / 2 : ℂ) *
    Complex.exp (-((2 * Real.pi * ξ : ℝ) : ℂ) ^ 2 / (4 * b ε))
  let R (ε ξ : ℝ) : ℂ := (𝓕 f) ξ * M ε ξ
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
      exact continuous_const.mul (Complex.continuous_ofReal.pow 2)
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      apply Eventually.of_forall
      intro x
      have hE : ‖Complex.exp (-(b ε) * (x : ℂ) ^ 2)‖ ≤ 1 := by
        rw [Complex.norm_exp, ← Real.exp_zero, ← Complex.ofReal_pow]
        apply Real.exp_le_exp.mpr
        simp only [Complex.mul_re, Complex.neg_re, Complex.ofReal_re, Complex.ofReal_im,
          mul_zero, sub_zero, hb]
        exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (show 0 < ε from hε).le) (sq_nonneg x)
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
    let B : ℝ := (Real.pi / |r|) ^ (1 / 2 : ℝ)
    refine tendsto_integral_filter_of_dominated_convergence (fun ξ => ‖(𝓕 f) ξ‖ * B)
      ?_ ?_ (hF.norm.mul_const B) ?_
    · apply Eventually.of_forall
      intro ε
      refine hF.aestronglyMeasurable.mul ?_
      apply Continuous.aestronglyMeasurable
      dsimp [M]
      refine continuous_const.mul (Complex.continuous_exp.comp ?_)
      exact ((Complex.continuous_ofReal.comp (continuous_const.mul continuous_id)).pow 2).neg.div_const _
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      apply Eventually.of_forall
      intro ξ
      have hB := gaussian_multiplier_norm_le (t := 2 * Real.pi * ξ) hr (show 0 < ε from hε).le
      exact (norm_mul _ _).le.trans (mul_le_mul_of_nonneg_left hB (norm_nonneg _))
    · apply Eventually.of_forall
      intro ξ
      have hlim := gaussian_abel_limit_imaginary_parameter hr (((2 * Real.pi * ξ : ℝ) : ℂ))
      have hM : Tendsto (fun ε => M ε ξ) (𝓝[>] (0 : ℝ)) (𝓝 (M 0 ξ)) := by
        have hEq : (fun ε : ℝ => ∫ x : ℝ,
            Complex.exp (Complex.I * ((2 * Real.pi * ξ : ℝ) : ℂ) * (x : ℂ)) *
              Complex.exp (-(b ε) * (x : ℂ) ^ 2)) =ᶠ[𝓝[>] (0 : ℝ)] fun ε => M ε ξ := by
          filter_upwards [self_mem_nhdsWithin] with ε hε
          exact fourierIntegral_gaussian (by simpa [hb] using (show 0 < ε from hε)) _
        simpa [b, M] using hlim.congr' hEq
      exact tendsto_const_nhds.mul hM
  have heq : (fun ε => ∫ x, L ε x) =ᶠ[𝓝[>] (0 : ℝ)] (fun ε => ∫ ξ, R ε ξ) := by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    exact damped_gaussian_pairing (by simpa [hb] using (show 0 < ε from hε)) hc hf hF
  simpa [L, R, M, b] using tendsto_nhds_unique hleft (hright.congr' heq.symm)

/-- The truncated scalar multiplier, expressed by the real-parameter
Taylor coefficients. -/
noncomputable def imaginaryQuadraticTaylor (n : ℕ) (c ξ : ℝ) : ℂ :=
  ∑ j ∈ Finset.range (n + 1), ((j ! : ℝ)⁻¹ * (ξ ^ 2) ^ j) • (((c : ℂ) * Complex.I) ^ j)

theorem imaginary_quadratic_taylor_pointwise (n : ℕ) (c ξ : ℝ) :
    ‖Complex.exp (((c : ℂ) * Complex.I) * ((ξ ^ 2 : ℝ) : ℂ)) -
      imaginaryQuadraticTaylor n c ξ‖ ≤
    (|c| ^ (n + 1) / (n ! : ℝ)) * (ξ ^ 2) ^ (n + 1) := by
  by_cases hx : ξ = 0
  · subst ξ
    have hsum : imaginaryQuadraticTaylor n c 0 = 1 := by
      unfold imaginaryQuadraticTaylor
      rw [Finset.sum_eq_single 0]
      · simp
      · intro j _ hj
        simp [zero_pow hj]
      · simp
    simp [hsum]
  · have h := imaginary_wave_taylor_remainder n c (ξ ^ 2) (sq_pos_of_ne_zero hx)
    unfold imaginaryQuadraticTaylor
    exact h.trans_eq (by ring)

/-- A Fourier moment bound controls the integrated multiplier Taylor error.
Neither cancellation nor a sign assumption on the complex amplitude is needed. -/
theorem imaginary_quadratic_multiplier_integral_error
    (n : ℕ) (c : ℝ) {F : ℝ → ℂ} (hF : Integrable F)
    (hMoment : Integrable (fun ξ : ℝ => ‖F ξ‖ * (ξ ^ 2) ^ (n + 1))) :
    ‖(∫ ξ : ℝ, F ξ * Complex.exp (((c : ℂ) * Complex.I) * ((ξ ^ 2 : ℝ) : ℂ))) -
      ∫ ξ : ℝ, F ξ * imaginaryQuadraticTaylor n c ξ‖ ≤
    (|c| ^ (n + 1) / (n ! : ℝ)) *
      ∫ ξ : ℝ, ‖F ξ‖ * (ξ ^ 2) ^ (n + 1) := by
  let C : ℝ := |c| ^ (n + 1) / (n ! : ℝ)
  let W (ξ : ℝ) : ℂ := Complex.exp (((c : ℂ) * Complex.I) * ((ξ ^ 2 : ℝ) : ℂ))
  let T (ξ : ℝ) : ℂ := imaginaryQuadraticTaylor n c ξ
  have hW : Continuous W := by dsimp [W]; fun_prop
  have hT : Continuous T := by
    unfold T imaginaryQuadraticTaylor
    apply continuous_finset_sum
    intro j _
    fun_prop
  have hw (ξ : ℝ) : ‖W ξ‖ ≤ 1 := by
    dsimp [W]
    rw [mul_right_comm (c : ℂ) Complex.I (((ξ ^ 2 : ℝ) : ℂ)),
      ← Complex.ofReal_mul, Complex.norm_exp_ofReal_mul_I]
  have h (ξ : ℝ) : ‖F ξ * (W ξ - T ξ)‖ ≤ C * (‖F ξ‖ * (ξ ^ 2) ^ (n + 1)) := by
    rw [norm_mul, ← mul_assoc, mul_comm C, mul_assoc]
    exact mul_le_mul_of_nonneg_left (imaginary_quadratic_taylor_pointwise n c ξ) (norm_nonneg (F ξ))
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
  change ‖(∫ ξ : ℝ, F ξ * W ξ) - ∫ ξ : ℝ, F ξ * T ξ‖ ≤ _
  rw [← integral_sub hExp hPoly]
  simp_rw [← mul_sub]
  calc
    _ ≤ ∫ ξ : ℝ, ‖F ξ * (W ξ - T ξ)‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ ξ : ℝ, C * (‖F ξ‖ * (ξ ^ 2) ^ (n + 1)) :=
      integral_mono hErr.norm (hMoment.const_mul C) h
    _ = _ := integral_const_mul C _

/-- A one-dimensional quadratic stationary-phase expansion with a weighted
Fourier-moment remainder. It is the flat, quadratic component of (A);
moving to uniform Morse coordinates and estimating the transformed amplitudes
are not part of this theorem. -/
theorem quadratic_stationary_phase_one_dimensional
    (n : ℕ) {r : ℝ} (hr : r ≠ 0) {f : ℝ → ℂ}
    (hc : Continuous f) (hf : Integrable f) (hF : Integrable (𝓕 f))
    (hMoment : Integrable (fun ξ : ℝ => ‖(𝓕 f) ξ‖ * (ξ ^ 2) ^ (n + 1))) :
    let C := ((Real.pi : ℂ) / ((r : ℂ) * Complex.I)) ^ (1 / 2 : ℂ)
    let c := Real.pi ^ 2 / r
    ‖(∫ x : ℝ, f x * Complex.exp (-((r : ℂ) * Complex.I) * (x : ℂ) ^ 2)) -
      C * (∫ ξ : ℝ, (𝓕 f) ξ * imaginaryQuadraticTaylor n c ξ)‖ ≤
      ‖C‖ * ((|c| ^ (n + 1) / (n ! : ℝ)) *
        ∫ ξ : ℝ, ‖(𝓕 f) ξ‖ * (ξ ^ 2) ^ (n + 1)) := by
  dsimp only
  let C := ((Real.pi : ℂ) / ((r : ℂ) * Complex.I)) ^ (1 / 2 : ℂ)
  let c := Real.pi ^ 2 / r
  have hphase (ξ : ℝ) :
      -((2 * Real.pi * ξ : ℝ) : ℂ) ^ 2 / (4 * ((r : ℂ) * Complex.I)) =
        ((c : ℂ) * Complex.I) * ((ξ ^ 2 : ℝ) : ℂ) := by
    rw [← mul_assoc, ← div_div, Complex.div_I]
    dsimp [c]
    push_cast
    field_simp [Complex.ofReal_ne_zero.mpr hr]
    ring
  have h := oscillatory_gaussian_pairing hr hc hf hF
  simp_rw [hphase] at h
  change (∫ x : ℝ, f x * Complex.exp (-((r : ℂ) * Complex.I) * (x : ℂ) ^ 2)) =
      ∫ ξ : ℝ, (𝓕 f) ξ * (C * Complex.exp (((c : ℂ) * Complex.I) * ((ξ ^ 2 : ℝ) : ℂ))) at h
  have h' :
      (∫ ξ : ℝ, (𝓕 f) ξ * (C * Complex.exp (((c : ℂ) * Complex.I) * ((ξ ^ 2 : ℝ) : ℂ)))) =
      C * (∫ ξ : ℝ, (𝓕 f) ξ * Complex.exp (((c : ℂ) * Complex.I) * ((ξ ^ 2 : ℝ) : ℂ))) := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [] with ξ
    ring
  rw [h, h', ← mul_sub, norm_mul]
  exact mul_le_mul_of_nonneg_left
    (imaginary_quadratic_multiplier_integral_error n c hF hMoment) (norm_nonneg C)

end Falconer
