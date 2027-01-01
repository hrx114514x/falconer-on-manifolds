import Falconer.DefiniteMorseIntegral
import Falconer.ActualIntrinsicTwoCap

/-! Conversion of chord-normalized frequencies to the actual separated
intrinsic distance convention of manuscript §3. The two signs are
handled by the same real positive rescaling, not conjugation. -/
open scoped BigOperators InnerProductSpace
namespace Falconer
set_option maxHeartbeats 600000

theorem physical_positive_cpow_scale {h : ℝ} (hh : 0 < h) {z : ℂ} (hz : z ≠ 0) (s : ℝ) :
    ((h : ℂ) * z) ^ (s : ℂ) = ((h ^ s : ℝ) : ℂ) * z ^ (s : ℂ) := by
  rw [Complex.ofReal_cpow hh.le, Complex.cpow_def_of_ne_zero (mul_ne_zero
    (Complex.ofReal_ne_zero.mpr hh.ne') hz), Complex.log_ofReal_mul hh hz,
    Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hh.ne'),
    Complex.cpow_def_of_ne_zero hz, add_mul, Complex.exp_add]
  rw [Complex.ofReal_log hh.le]

theorem physical_gaussian_prefactor_scale {P h r : ℝ} (hP : 0 < P) (hh : 0 < h)
    (hr : 0 < r) (sign : ℝ) (hs : sign = 1 ∨ sign = -1)
    (n : ℕ) :
    let lam := r * (P*h)
    ((Real.pi : ℂ) / (((sign * (r*P)/2 : ℝ) : ℂ) * Complex.I)) ^ ((n:ℝ)/2 : ℂ) =
      ((h ^ ((n:ℝ)/2) : ℝ) : ℂ) *
      ((Real.pi : ℂ) / (((sign * lam/2 : ℝ) : ℂ) * Complex.I)) ^ ((n:ℝ)/2 : ℂ) := by
  dsimp only
  have hs0 : sign ≠ 0 := by rcases hs with h | h <;> rw [h] <;> norm_num
  have hf : (Real.pi : ℂ) / (((sign * (r*P)/2 : ℝ) : ℂ) * Complex.I) =
      (h : ℂ) * ((Real.pi : ℂ) / (((sign * (r*(P*h))/2 : ℝ) : ℂ) * Complex.I)) := by
    let z : ℂ := ((sign * (r*P)/2 : ℝ):ℂ) * Complex.I
    have hz : z ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr (div_ne_zero
      (mul_ne_zero hs0 (mul_ne_zero hr.ne' hP.ne')) (by norm_num))) Complex.I_ne_zero
    have he : (((sign * (r*(P*h))/2 : ℝ):ℂ) * Complex.I) = (h:ℂ)*z := by
      dsimp [z]; push_cast; ring
    rw [he]
    change (Real.pi : ℂ) / z = (h:ℂ) * ((Real.pi : ℂ) / ((h:ℂ)*z))
    field_simp [hz,Complex.ofReal_ne_zero.mpr hh.ne'] <;> ring
  let z : ℂ := (Real.pi : ℂ) / (((sign * (r*(P*h))/2 : ℝ) : ℂ) * Complex.I)
  have hz : z ≠ 0 := div_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
    (mul_ne_zero (Complex.ofReal_ne_zero.mpr (div_ne_zero
      (mul_ne_zero hs0 (mul_ne_zero hr.ne' (mul_ne_zero hP.ne' hh.ne'))) (by norm_num))) Complex.I_ne_zero)
  have he : ((n:ℝ)/2 : ℂ) = (((n:ℝ)/2 : ℝ):ℂ) := by push_cast; rfl
  rw [he]
  change _ ^ (((n:ℝ)/2 : ℝ):ℂ) = ((h ^ ((n:ℝ)/2) : ℝ):ℂ) * z ^ (((n:ℝ)/2 : ℝ):ℂ)
  rw [hf]
  exact physical_positive_cpow_scale hh hz ((n:ℝ)/2)

theorem physical_gaussian_word_power {P h r : ℝ} (hP : 0 < P) (hh : 0 < h)
    (hr : 0 < r) (sign : ℝ) (hs : sign = 1 ∨ sign = -1)
    (j : ℕ) :
    let lam := r*(P*h)
    (-Complex.I / (2 * ((sign*(r*P) : ℝ):ℂ))) ^ j =
      ((h^j : ℝ) : ℂ) * (-Complex.I / (2 * ((sign*lam : ℝ):ℂ))) ^ j := by
  dsimp only
  rw [Complex.ofReal_pow, ← mul_pow]
  congr 1
  have hs0 : sign ≠ 0 := by rcases hs with h | h <;> rw [h] <;> norm_num
  let z : ℂ := 2 * ((sign*(r*P) : ℝ):ℂ)
  have hz : z ≠ 0 := mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr
    (mul_ne_zero hs0 (mul_ne_zero hr.ne' hP.ne')))
  have he : 2 * ((sign*(r*(P*h)) : ℝ):ℂ) = (h:ℂ)*z := by
    dsimp [z]; push_cast; ring
  rw [he]
  change -Complex.I / z = (h:ℂ) * (-Complex.I / ((h:ℂ)*z))
  field_simp [hz,Complex.ofReal_ne_zero.mpr hh.ne'] <;> ring

theorem physical_power_convert {h f : ℝ} (hh : 0 < h) (hf : 0 < f) (s : ℝ) :
    f ^ (-s) = h^s * (f*h)^(-s) := by
  rw [Real.mul_rpow hf.le hh.le, Real.rpow_neg hh.le]
  have hn := Real.rpow_ne_zero hh.le hh.ne'
  field_simp

/-- Rescaling a decaying real frequency power costs only an upper bound
on the positive distance/chord ratio. -/
theorem physical_remainder_scale {h f H C W s : ℝ} (hh : 0 < h) (hf : 0 < f)
    (hH : h ≤ H) (hs : 0 ≤ s) (hC : 0 ≤ C) (hW : 0 ≤ W) :
    C * f ^ (-s) * W ≤ (C*H^s) * (f*h)^(-s) * W := by
  rw [physical_power_convert hh hf s]
  have hle := Real.rpow_le_rpow hh.le hH hs
  calc
    _ = (C*h^s) * (f*h)^(-s) * W := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hle hC) (Real.rpow_nonneg (by positivity) _)) hW

theorem physical_stationary_prefactor (r P h sign : ℝ) :
    realPhaseExp (r*P) (sign*h) = realPhaseExp (r*(P*h)) sign := by
  unfold realPhaseExp
  congr 2
  ring

/-- Actual physical chord equals the positive chart dilation times the
absolute signed segment parameter. Thus a calibrated critical value
stated in zoom coordinates becomes D = P h. -/
theorem physical_chord_dist {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a s : ℝ} (ha : 0 < a) (y θ : E) (hθ : ‖θ‖ = 1) :
    dist (a • (y + s • θ)) (a • y) = a * |s| := by
  rw [dist_eq_norm, smul_add, add_sub_cancel_left, norm_smul, norm_smul,
    hθ, mul_one, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos ha]

theorem physical_calibrated_value {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a s D h : ℝ} (ha : 0 < a) (y θ : E) (hθ : ‖θ‖ = 1)
    (hD : D = a * |s| * h) :
    D = dist (a • (y+s • θ)) (a • y) * h := by
  rwa [physical_chord_dist ha y θ hθ]

example : (2:ℝ)^(-(3:ℝ)) = (3:ℝ)^(3:ℝ) * (2*3:ℝ)^(-(3:ℝ)) :=
  physical_power_convert (by norm_num) (by norm_num) _

/-- The converted finite sum has coefficient h^(s+j) at order j.
This does not modify the complex symbol even for the reflected sign. -/
theorem physical_expansion_sum {P h r : ℝ} (hP : 0 < P) (hh : 0 < h)
    (hr : 0 < r) (sign s : ℝ) (J : ℕ) (C : ℕ → ℂ) :
    let f := r*P
    let lam := r*(P*h)
    realPhaseExp f (sign*h) *
      (∑ j ∈ Finset.range J, ((f ^ (-(s + j)) : ℝ) : ℂ) * C j) =
    realPhaseExp lam sign *
      (∑ j ∈ Finset.range J, ((lam ^ (-(s + j)) : ℝ) : ℂ) *
        (((h ^ (s + j) : ℝ) : ℂ) * C j)) := by
  dsimp only
  rw [physical_stationary_prefactor]
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  rw [physical_power_convert hh (mul_pos hr hP) (s+j)]
  rw [show r*P*h = r*(P*h) by ring, Complex.ofReal_mul]
  ring

/-- A stronger remote decay order fits the common stationary remainder
at high frequency. W and lam are both at least one. -/
theorem physical_remote_common_remainder {lam W C s t q e : ℝ}
    (hlam : 1 ≤ lam) (hW : 1 ≤ W) (hC : 0 ≤ C)
    (hst : s ≤ t) (hqe : q ≤ e) :
    C * lam ^ (-t) * W^q ≤ C * lam^(-s) * W^e := by
  apply mul_le_mul
  · exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hlam (neg_le_neg hst)) hC
  · exact Real.rpow_le_rpow_of_exponent_le hW hqe
  · exact Real.rpow_nonneg (by linarith) _
  · positivity

/-- Strip the signed Gaussian frequency into a nonzero constant
and a positive real power; the sign remains in the constant. -/
theorem physical_gaussian_prefactor_normalize {f : ℝ} (hf : 0 < f)
    (sign : ℝ) (hs : sign = 1 ∨ sign = -1) (n : ℕ) :
    ((Real.pi : ℂ) / (((sign * f/2 : ℝ) : ℂ) * Complex.I)) ^ ((n:ℝ)/2 : ℂ) =
      ((f ^ (-((n:ℝ)/2)) : ℝ) : ℂ) *
      ((Real.pi : ℂ) / (((sign /2 : ℝ) : ℂ) * Complex.I)) ^ ((n:ℝ)/2 : ℂ) := by
  have H := physical_gaussian_prefactor_scale hf (inv_pos.mpr hf) zero_lt_one sign hs n
  dsimp only at H
  rw [one_mul,mul_inv_cancel₀ hf.ne',one_mul,mul_one,Real.inv_rpow hf.le,
    ← Real.rpow_neg hf.le] at H
  exact H

theorem physical_gaussian_word_normalize {f : ℝ} (hf : 0 < f)
    (sign : ℝ) (hs : sign = 1 ∨ sign = -1) (j : ℕ) :
    (-Complex.I / (2 * ((sign*f : ℝ):ℂ))) ^ j =
      ((f ^ (- (j:ℝ)) : ℝ) : ℂ) * (-Complex.I / (2 * (sign:ℂ))) ^ j := by
  have H := physical_gaussian_word_power hf (inv_pos.mpr hf) zero_lt_one sign hs j
  dsimp only at H
  rw [one_mul,mul_inv_cancel₀ hf.ne',one_mul,mul_one,inv_pow,← Real.rpow_natCast,
    ← Real.rpow_neg hf.le] at H
  exact H

/-- The exact finite Gaussian polynomial from the near-cap theorem,
with its distance-convention coefficients independent of radial
frequency and with unchanged complex symbol words. -/
theorem physical_gaussian_distance_polynomial {r P h : ℝ} (hr : 0 < r)
    (hP : 0 < P) (hh : 0 < h) (sign : ℝ) (hs : sign = 1 ∨ sign = -1)
    (n J : ℕ) (word : ℕ → ℂ) :
    let f := r*P
    let lam := r*(P*h)
    let C := ((Real.pi : ℂ) / (((sign /2 : ℝ) : ℂ) * Complex.I)) ^ ((n:ℝ)/2 : ℂ)
    realPhaseExp f (sign*h) *
      (((Real.pi : ℂ) / (((sign * f/2 : ℝ) : ℂ) * Complex.I)) ^ ((n:ℝ)/2 : ℂ) *
        ∑ j ∈ Finset.range J, (-Complex.I / (2 * ((sign*f : ℝ):ℂ))) ^ j * word j) =
    realPhaseExp lam sign *
      ∑ j ∈ Finset.range J, ((lam ^ (-((n:ℝ)/2+j)) : ℝ):ℂ) *
        (((h ^ ((n:ℝ)/2+j) : ℝ):ℂ) * (C * ((-Complex.I /
          (2 * (sign:ℂ))) ^ j * word j))) := by
  dsimp only
  rw [← physical_expansion_sum hP hh hr sign ((n:ℝ)/2) J]
  congr 1
  rw [physical_gaussian_prefactor_normalize (mul_pos hr hP) sign hs n, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  rw [physical_gaussian_word_normalize (mul_pos hr hP) sign hs j,
    neg_add, Real.rpow_add (mul_pos hr hP),Complex.ofReal_mul]
  ring

/-- Exact real magnitude of the Gaussian remainder before changing
distance convention, with factorial and Fourier moment included in K. -/
theorem physical_gaussian_remainder_factor {f : ℝ} (hf : 0 < f)
    (sign : ℝ) (hs : sign = 1 ∨ sign = -1) (s : ℝ) (J : ℕ) (K : ℝ) :
    (Real.pi / |sign*f/2|)^s * (Real.pi^2 / |sign*f/2|)^J * K =
      ((2*Real.pi)^s * (2*Real.pi^2)^J * K) * f^(-(s+J)) := by
  have ha : |sign*f/2| = f/2 := by
    rw [abs_div,abs_mul,abs_of_pos hf]
    rcases hs with h | h <;> rw [h] <;> norm_num
  rw [ha,show Real.pi / (f/2) = (2*Real.pi)/f by ring,
    show Real.pi^2 / (f/2) = (2*Real.pi^2)/f by ring,
    Real.div_rpow (by positivity) hf.le,div_pow,neg_add,
    Real.rpow_add hf,Real.rpow_neg hf.le,Real.rpow_neg hf.le,Real.rpow_natCast]
  ring

end Falconer
