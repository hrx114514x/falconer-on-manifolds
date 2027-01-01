import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# One-dimensional nonstationary integration

This gives the exact integration-by-parts identity for a variable real phase
with a derivative-weighted amplitude, and repeated inverse-frequency decay
for the radial linear-phase case. The uniform angular derivative estimates
and construction of the angular cutoffs are separate inputs to (B).
-/

open MeasureTheory Set
open scoped Interval

namespace Falconer

/-- Integration by parts with a variable phase. On a nonstationary region,
`g` can be taken to be the input amplitude divided by the phase derivative. -/
theorem phase_integral_parts {a b : ℝ} {φ ψ : ℝ → ℝ} {g g' : ℝ → ℂ}
    (k : ℂ)
    (hφ : ContinuousOn φ [[a, b]]) (hψ : ContinuousOn ψ [[a, b]])
    (hφd : ∀ x ∈ Ioo (min a b) (max a b), HasDerivAt φ (ψ x) x)
    (hg : ContinuousOn g [[a, b]])
    (hgd : ∀ x ∈ Ioo (min a b) (max a b), HasDerivAt g (g' x) x)
    (hgi : IntervalIntegrable g' volume a b) (ha : g a = 0) (hb : g b = 0) :
    k * (∫ x in a..b, Complex.exp (k * (φ x : ℂ)) * ((ψ x : ℂ) * g x)) =
      -(∫ x in a..b, Complex.exp (k * (φ x : ℂ)) * g' x) := by
  let v (x : ℝ) := Complex.exp (k * (φ x : ℂ))
  let v' (x : ℝ) := v x * (k * (ψ x : ℂ))
  have hv : ContinuousOn v [[a, b]] :=
    Complex.continuous_exp.comp_continuousOn
      (continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn hφ))
  have hvc : ContinuousOn v' [[a, b]] :=
    hv.mul (continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn hψ))
  have hvd (x : ℝ) (hx : x ∈ Ioo (min a b) (max a b)) : HasDerivAt v (v' x) x :=
    (((hφd x hx).ofReal_comp).const_mul k).cexp
  have h := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    hg hv hgd hvd hgi hvc.intervalIntegrable
  simp only [ha, hb, zero_mul, sub_self, zero_sub] at h
  rw [← intervalIntegral.integral_const_mul]
  calc
    _ = ∫ x in a..b, g x * v' x := by
      apply intervalIntegral.integral_congr
      intro x _
      simp only [v', v]
      ring
    _ = -(∫ x in a..b, g' x * v x) := h
    _ = _ := by
      congr 1
      apply intervalIntegral.integral_congr
      intro x _
      exact mul_comm _ _

/-- On an interval with nowhere-vanishing phase derivative, one can use the
actual quotient of the amplitude by that derivative as the integration-by-parts
amplitude. This identifies the transformed amplitude explicitly. -/
theorem phase_integral_parts_of_nonvanishing_derivative
    {a b : ℝ} {φ ψ ψ' : ℝ → ℝ} {f f' : ℝ → ℂ} (k : ℂ)
    (hφ : ContinuousOn φ [[a, b]]) (hψ : ContinuousOn ψ [[a, b]])
    (hψ' : ContinuousOn ψ' [[a, b]]) (hφd : ∀ x ∈ Ioo (min a b) (max a b),
      HasDerivAt φ (ψ x) x)
    (hψd : ∀ x ∈ Ioo (min a b) (max a b), HasDerivAt ψ (ψ' x) x)
    (hNZ : ∀ x ∈ [[a, b]], ψ x ≠ 0)
    (hf : ContinuousOn f [[a, b]]) (hf' : ContinuousOn f' [[a, b]])
    (hfd : ∀ x ∈ Ioo (min a b) (max a b), HasDerivAt f (f' x) x)
    (ha : f a = 0) (hb : f b = 0) :
    k * (∫ x in a..b, Complex.exp (k * (φ x : ℂ)) * f x) =
      -(∫ x in a..b, Complex.exp (k * (φ x : ℂ)) *
        ((f' x * (ψ x : ℂ) - f x * (ψ' x : ℂ)) / (ψ x : ℂ) ^ 2)) := by
  let g (x : ℝ) := f x / (ψ x : ℂ)
  let g' (x : ℝ) := (f' x * (ψ x : ℂ) - f x * (ψ' x : ℂ)) / (ψ x : ℂ) ^ 2
  have hnz (x : ℝ) (hx : x ∈ [[a, b]]) : (ψ x : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (hNZ x hx)
  have hcψ : ContinuousOn (fun x => (ψ x : ℂ)) [[a, b]] :=
    Complex.continuous_ofReal.comp_continuousOn hψ
  have hcψ' : ContinuousOn (fun x => (ψ' x : ℂ)) [[a, b]] :=
    Complex.continuous_ofReal.comp_continuousOn hψ'
  have hg : ContinuousOn g [[a, b]] := hf.div hcψ hnz
  have hgi : ContinuousOn g' [[a, b]] :=
    ((hf'.mul hcψ).sub (hf.mul hcψ')).div (hcψ.pow 2)
      (fun x hx => pow_ne_zero _ (hnz x hx))
  have hgd (x : ℝ) (hx : x ∈ Ioo (min a b) (max a b)) : HasDerivAt g (g' x) x :=
    (hfd x hx).div (hψd x hx).ofReal_comp (hnz x (mem_Icc_of_Ioo hx))
  have heq : (∫ x in a..b, Complex.exp (k * (φ x : ℂ)) * f x) =
      ∫ x in a..b, Complex.exp (k * (φ x : ℂ)) * ((ψ x : ℂ) * g x) := by
    apply intervalIntegral.integral_congr
    intro x hx
    dsimp [g]
    rw [mul_comm (ψ x : ℂ) _, div_mul_cancel₀ (f x) (hnz x hx)]
  rw [heq]
  exact phase_integral_parts k hφ hψ hφd hg hgd hgi.intervalIntegrable
    (by simp [g, ha]) (by simp [g, hb])

/-- A lower bound on the phase speed controls the derivative of the quotient
amplitude by explicit powers of that lower bound. -/
theorem quotient_amplitude_derivative_bound
    {f f' : ℂ} {ψ ψ' m A A' P : ℝ} (hm : 0 < m) (hψ : m ≤ |ψ|)
    (hf : ‖f‖ ≤ A) (hf' : ‖f'‖ ≤ A') (hψ' : |ψ'| ≤ P) :
    ‖(f' * (ψ : ℂ) - f * (ψ' : ℂ)) / (ψ : ℂ) ^ 2‖ ≤ A' / m + A * P / m ^ 2 := by
  have hp : 0 < |ψ| := hm.trans_le hψ
  have hA : 0 ≤ A := (norm_nonneg f).trans hf
  have hP : 0 ≤ P := (abs_nonneg _).trans hψ'
  calc
    _ ≤ (‖f'‖ * |ψ| + ‖f‖ * |ψ'|) / |ψ| ^ 2 := by
      rw [norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs]
      apply div_le_div_of_nonneg_right _ (sq_nonneg _)
      simpa only [norm_mul, Complex.norm_real, Real.norm_eq_abs] using
        (norm_sub_le (f' * (ψ : ℂ)) (f * (ψ' : ℂ)))
    _ = ‖f'‖ / |ψ| + ‖f‖ * |ψ'| / |ψ| ^ 2 := by
      rw [add_div]
      congr 1
      rw [pow_two, ← div_div, mul_div_cancel_right₀ _ (ne_of_gt hp)]
    _ ≤ A' / m + A * P / m ^ 2 := by
      apply add_le_add
      · exact (div_le_div_of_nonneg_left (norm_nonneg _) hm hψ).trans
          (div_le_div_of_nonneg_right hf' hm.le)
      · have hnorm : ‖f‖ * |ψ'| ≤ A * P :=
          mul_le_mul hf hψ' (abs_nonneg _) hA
        have hden : m ^ 2 ≤ |ψ| ^ 2 := pow_le_pow_left₀ hm.le hψ _
        exact (div_le_div_of_nonneg_left (mul_nonneg (norm_nonneg _) (abs_nonneg _))
          (sq_pos_of_pos hm) hden).trans (div_le_div_of_nonneg_right hnorm (sq_nonneg _))

/-- A quantitative one-step nonstationary phase bound over a finite interval,
with constants explicit in the minimum speed and the first derivatives. -/
theorem phase_integral_decay_once
    {a b r m A A' P : ℝ} (hr : r ≠ 0) {φ ψ ψ' : ℝ → ℝ} {f f' : ℝ → ℂ}
    (hm : 0 < m) (hψ₀ : ∀ x ∈ [[a, b]], m ≤ |ψ x|)
    (hf₀ : ∀ x ∈ [[a, b]], ‖f x‖ ≤ A) (hf₁ : ∀ x ∈ [[a, b]], ‖f' x‖ ≤ A')
    (hψ₁ : ∀ x ∈ [[a, b]], |ψ' x| ≤ P)
    (hφ : ContinuousOn φ [[a, b]]) (hψ : ContinuousOn ψ [[a, b]])
    (hψ' : ContinuousOn ψ' [[a, b]])
    (hφd : ∀ x ∈ Ioo (min a b) (max a b), HasDerivAt φ (ψ x) x)
    (hψd : ∀ x ∈ Ioo (min a b) (max a b), HasDerivAt ψ (ψ' x) x)
    (hf : ContinuousOn f [[a, b]]) (hf' : ContinuousOn f' [[a, b]])
    (hfd : ∀ x ∈ Ioo (min a b) (max a b), HasDerivAt f (f' x) x)
    (ha : f a = 0) (hb : f b = 0) :
    ‖∫ x in a..b, Complex.exp (((r : ℂ) * Complex.I) * (φ x : ℂ)) * f x‖ ≤
      (A' / m + A * P / m ^ 2) * |b - a| / |r| := by
  have hNZ (x : ℝ) (hx : x ∈ [[a, b]]) : ψ x ≠ 0 := abs_pos.mp (hm.trans_le (hψ₀ x hx))
  have h := congrArg norm
    (phase_integral_parts_of_nonvanishing_derivative ((r : ℂ) * Complex.I)
      hφ hψ hψ' hφd hψd hNZ hf hf' hfd ha hb)
  simp only [norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I,
    mul_one] at h
  apply (le_div_iff₀ (abs_pos.mpr hr)).mpr
  rw [mul_comm, h]
  apply intervalIntegral.norm_integral_le_of_norm_le_const
  intro x hx
  have hxc : x ∈ [[a, b]] := uIoc_subset_uIcc hx
  rw [norm_mul, mul_right_comm (r : ℂ) Complex.I (φ x : ℂ), ← Complex.ofReal_mul,
    Complex.norm_exp_ofReal_mul_I, one_mul]
  exact quotient_amplitude_derivative_bound hm (hψ₀ x hxc) (hf₀ x hxc) (hf₁ x hxc) (hψ₁ x hxc)

/-- Repeated variable-phase integration by parts on an interval. Each next
amplitude is the derivative of the previous amplitude divided by the phase
derivative; boundary cancellation is required at every step. -/
theorem phase_integral_parts_iterated {a b : ℝ} {φ ψ ψ' : ℝ → ℝ} (k : ℂ)
    (f f' : ℕ → ℝ → ℂ)
    (hφ : ContinuousOn φ [[a, b]]) (hψ : ContinuousOn ψ [[a, b]])
    (hψ' : ContinuousOn ψ' [[a, b]])
    (hφd : ∀ x ∈ Ioo (min a b) (max a b), HasDerivAt φ (ψ x) x)
    (hψd : ∀ x ∈ Ioo (min a b) (max a b), HasDerivAt ψ (ψ' x) x)
    (hNZ : ∀ x ∈ [[a, b]], ψ x ≠ 0)
    (hc : ∀ n, ContinuousOn (f n) [[a, b]])
    (hc' : ∀ n, ContinuousOn (f' n) [[a, b]])
    (hd : ∀ n, ∀ x ∈ Ioo (min a b) (max a b), HasDerivAt (f n) (f' n x) x)
    (hz : ∀ n, f n a = 0 ∧ f n b = 0)
    (hnext : ∀ n x, x ∈ [[a, b]] →
      f (n + 1) x = (f' n x * (ψ x : ℂ) - f n x * (ψ' x : ℂ)) / (ψ x : ℂ) ^ 2)
    (n : ℕ) :
    k ^ n * (∫ x in a..b, Complex.exp (k * (φ x : ℂ)) * f 0 x) =
      (-1 : ℂ) ^ n * (∫ x in a..b, Complex.exp (k * (φ x : ℂ)) * f n x) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h := phase_integral_parts_of_nonvanishing_derivative k hφ hψ hψ' hφd hψd
      hNZ (hc n) (hc' n) (hd n) (hz n).1 (hz n).2
    have heq :
        (∫ x in a..b, Complex.exp (k * (φ x : ℂ)) *
          ((f' n x * (ψ x : ℂ) - f n x * (ψ' x : ℂ)) / (ψ x : ℂ) ^ 2)) =
        ∫ x in a..b, Complex.exp (k * (φ x : ℂ)) * f (n + 1) x := by
      apply intervalIntegral.integral_congr
      intro x hx
      exact congrArg (fun z => Complex.exp (k * (φ x : ℂ)) * z) (hnext n x hx).symm
    rw [heq] at h
    rw [pow_succ', mul_assoc, ih, ← mul_assoc, mul_comm k, mul_assoc, h, pow_succ]
    ring

/-- One radial step for frequency `k` and linear phase `x ↦ k*x`. -/
theorem radial_integral_parts {a b : ℝ} {g g' : ℝ → ℂ} (k : ℂ)
    (hg : ContinuousOn g [[a, b]])
    (hgd : ∀ x ∈ Ioo (min a b) (max a b), HasDerivAt g (g' x) x)
    (hgi : IntervalIntegrable g' volume a b) (ha : g a = 0) (hb : g b = 0) :
    k * (∫ x in a..b, Complex.exp (k * (x : ℂ)) * g x) =
      -(∫ x in a..b, Complex.exp (k * (x : ℂ)) * g' x) := by
  simpa using phase_integral_parts (φ := id) (ψ := fun _ => 1) k
    continuous_id.continuousOn continuousOn_const (fun x _ => hasDerivAt_id x)
    hg hgd hgi ha hb

/-- Repeated radial integrations by parts, with endpoint cancellation and an
integrable derivative at each order. This identity retains the frequency
power explicitly instead of hiding it in a constant. -/
theorem radial_integral_parts_iterated {a b : ℝ} (k : ℂ) (g : ℕ → ℝ → ℂ)
    (hc : ∀ n, ContinuousOn (g n) [[a, b]])
    (hd : ∀ n, ∀ x ∈ Ioo (min a b) (max a b), HasDerivAt (g n) (g (n + 1) x) x)
    (hz : ∀ n, g n a = 0 ∧ g n b = 0) (n : ℕ) :
    k ^ n * (∫ x in a..b, Complex.exp (k * (x : ℂ)) * g 0 x) =
      (-1 : ℂ) ^ n * (∫ x in a..b, Complex.exp (k * (x : ℂ)) * g n x) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h := radial_integral_parts k (hc n) (hd n) (hc (n + 1)).intervalIntegrable
      (hz n).1 (hz n).2
    rw [pow_succ', mul_assoc, ih, ← mul_assoc, mul_comm k, mul_assoc, h, pow_succ]
    ring

/-- For imaginary linear phase, the remaining integral is controlled by the
L¹ size of the final amplitude, giving a full radial inverse-frequency bound. -/
theorem radial_integral_decay {a b r : ℝ} (hab : a ≤ b) (hr : r ≠ 0)
    (g : ℕ → ℝ → ℂ) (hc : ∀ n, ContinuousOn (g n) [[a, b]])
    (hd : ∀ n, ∀ x ∈ Ioo (min a b) (max a b), HasDerivAt (g n) (g (n + 1) x) x)
    (hz : ∀ n, g n a = 0 ∧ g n b = 0) (n : ℕ) :
    ‖∫ x in a..b, Complex.exp (((r : ℂ) * Complex.I) * (x : ℂ)) * g 0 x‖ ≤
      (∫ x in a..b, ‖g n x‖) / |r| ^ n := by
  have h := congrArg norm (radial_integral_parts_iterated ((r : ℂ) * Complex.I) g hc hd hz n)
  simp only [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
    Complex.norm_I, Complex.norm_real, Real.norm_eq_abs, mul_one] at h
  apply (le_div_iff₀ (pow_pos (abs_pos.mpr hr) _)).mpr
  rw [mul_comm, h]
  refine (intervalIntegral.norm_integral_le_integral_norm hab).trans_eq ?_
  apply intervalIntegral.integral_congr
  intro x _
  dsimp only
  rw [norm_mul, mul_right_comm (r : ℂ) Complex.I (x : ℂ), ← Complex.ofReal_mul,
    Complex.norm_exp_ofReal_mul_I, one_mul]

end Falconer
