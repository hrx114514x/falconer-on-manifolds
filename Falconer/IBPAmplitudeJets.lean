import Falconer.Nonstationary
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

open Filter Set MeasureTheory
open scoped Topology ContDiff BigOperators Interval

namespace Falconer

/-- The successive amplitudes in variable-phase integration by parts.
Here the reciprocal phase derivative is extended smoothly outside the slice. -/
noncomputable def ibpAmplitude (h f : ℝ → ℂ) : ℕ → ℝ → ℂ
  | 0 => f
  | j+1 => deriv (fun t => ibpAmplitude h f j t * h t)

theorem ibpAmplitude_contDiff {h f : ℝ → ℂ}
    (hh : ContDiff ℝ ∞ h) (hf : ContDiff ℝ ∞ f) :
    ∀ j, ContDiff ℝ ∞ (ibpAmplitude h f j) := by
  intro j
  induction j with
  | zero => exact hf
  | succ j ih =>
      exact (contDiff_infty_iff_deriv.mp (ih.mul hh)).2

theorem ibpAmplitude_eventually_zero {h f : ℝ → ℂ} {x : ℝ}
    (hf : f =ᶠ[𝓝 x] (0 : ℝ → ℂ)) :
    ∀ j, ibpAmplitude h f j =ᶠ[𝓝 x] (0 : ℝ → ℂ) := by
  intro j
  induction j with
  | zero => exact hf
  | succ j ih =>
      have he : (fun t => ibpAmplitude h f j t * h t) =ᶠ[𝓝 x] (0 : ℝ → ℂ) := by
        filter_upwards [ih] with t ht
        exact mul_eq_zero.mpr (Or.inl ht)
      have hzero : deriv (0 : ℝ → ℂ) = 0 := deriv_zero
      simpa only [ibpAmplitude, hzero] using he.deriv

/-- Finite positive constants that track differentiations of the amplitude
and the reciprocal without losing any power of the common derivative scale. -/
noncomputable def ibpJetBudget (A B : ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0, k => A k
  | j+1, k => ∑ i ∈ Finset.range (k+2),
      ((k+1).choose i : ℝ) * ibpJetBudget A B j i * B (k+1-i)

theorem ibpJetBudget_nonneg {A B : ℕ → ℝ} (hA : ∀ i, 0 ≤ A i) (hB : ∀ i, 0 ≤ B i) :
    ∀ j k, 0 ≤ ibpJetBudget A B j k := by
  intro j
  induction j with
  | zero => exact hA
  | succ j ih =>
      intro k
      exact Finset.sum_nonneg (fun i _ =>
        mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (ih i)) (hB _))

theorem norm_iteratedDeriv_ibpAmplitude_le {h f : ℝ → ℂ}
    (hh : ContDiff ℝ ∞ h) (hf : ContDiff ℝ ∞ f)
    {A B : ℕ → ℝ} (hA : ∀ i, 0 ≤ A i) (hB : ∀ i, 0 ≤ B i)
    {W : ℝ} (hW : 0 ≤ W) (x : ℝ) (N : ℕ)
    (ha : ∀ i ≤ N, ‖iteratedDeriv i f x‖ ≤ A i * W^i)
    (hb : ∀ i ≤ N, ‖iteratedDeriv i h x‖ ≤ B i * W^i) :
    ∀ j k, j+k ≤ N →
      ‖iteratedDeriv k (ibpAmplitude h f j) x‖ ≤ ibpJetBudget A B j k * W^(j+k) := by
  intro j
  induction j with
  | zero =>
      intro k hk
      simpa only [ibpJetBudget, ibpAmplitude, zero_add] using ha k (by omega)
  | succ j ih =>
      intro k hk
      have hp := norm_iteratedFDeriv_mul_le (ibpAmplitude_contDiff hh hf j) hh
        x (n := k+1) (WithTop.coe_le_coe.mpr le_top)
      simp only [norm_iteratedFDeriv_eq_norm_iteratedDeriv] at hp
      change ‖iteratedDeriv k (deriv (fun t => ibpAmplitude h f j t * h t)) x‖ ≤ _
      rw [← iteratedDeriv_succ']
      refine hp.trans ?_
      rw [ibpJetBudget, Finset.sum_mul]
      apply Finset.sum_le_sum
      intro i hi
      have hi' : i ≤ k+1 := by have := Finset.mem_range.mp hi; omega
      calc
        _ ≤ ((k+1).choose i : ℝ) * (ibpJetBudget A B j i * W^(j+i)) *
              (B (k+1-i) * W^(k+1-i)) := by
          apply mul_le_mul
          · exact mul_le_mul_of_nonneg_left (ih i (by omega)) (Nat.cast_nonneg _)
          · exact hb (k+1-i) (by omega)
          · exact norm_nonneg _
          · exact mul_nonneg (Nat.cast_nonneg _)
              (mul_nonneg (ibpJetBudget_nonneg hA hB j i) (pow_nonneg hW _))
        _ = _ := by
          have he : W^(j+i)*W^(k+1-i) = W^(j+1+k) := by
            rw [←pow_add, show j+i+(k+1-i)=j+1+k by omega]
          rw [←he]
          ring

/-- Exact repeated identity, using an inverse phase derivative only where
the interval integral is taken, not on the whole ambient line. -/
theorem phase_integral_parts_ibpAmplitude {a b : ℝ} {φ q : ℝ → ℝ} {h f : ℝ → ℂ}
    (r : ℝ) (hφ : ContinuousOn φ [[a,b]]) (hq : ContinuousOn q [[a,b]])
    (hφd : ∀ x ∈ Ioo (min a b) (max a b), HasDerivAt φ (q x) x)
    (hh : ContDiff ℝ ∞ h) (hf : ContDiff ℝ ∞ f)
    (hi : ∀ x ∈ [[a,b]], (q x : ℂ) * h x = 1)
    (ha : f =ᶠ[𝓝 a] (0 : ℝ → ℂ)) (hb : f =ᶠ[𝓝 b] (0 : ℝ → ℂ)) (J : ℕ) :
    ((r : ℂ)*Complex.I)^J *
      (∫ x in a..b, Complex.exp (((r : ℂ)*Complex.I) * (φ x : ℂ)) * f x) =
    (-1 : ℂ)^J *
      (∫ x in a..b, Complex.exp (((r : ℂ)*Complex.I) * (φ x : ℂ)) * ibpAmplitude h f J x) := by
  let k := (r : ℂ)*Complex.I
  change k^J * _ = _
  induction J with
  | zero => simp [ibpAmplitude]
  | succ j ih =>
      let g (x : ℝ) := ibpAmplitude h f j x * h x
      have hg : ContDiff ℝ ∞ g := (ibpAmplitude_contDiff hh hf j).mul hh
      have hg' : Continuous (deriv g) := (contDiff_infty_iff_deriv.mp hg).2.continuous
      have hd (x : ℝ) : HasDerivAt g (deriv g x) x :=
        ((contDiff_infty_iff_deriv.mp hg).1 x).hasDerivAt
      have hga : g a = 0 := by simp [g,(ibpAmplitude_eventually_zero ha j).eq_of_nhds]
      have hgb : g b = 0 := by simp [g,(ibpAmplitude_eventually_zero hb j).eq_of_nhds]
      have hstep := phase_integral_parts k hφ hq hφd hg.continuous.continuousOn
        (fun x _ => hd x) (hg'.intervalIntegrable a b) hga hgb
      have hm : (∫ x in a..b, Complex.exp (k * (φ x : ℂ)) * ((q x : ℂ) * g x)) =
          ∫ x in a..b, Complex.exp (k * (φ x : ℂ)) * ibpAmplitude h f j x := by
        apply intervalIntegral.integral_congr
        intro x hx
        simp only [g]
        rw [mul_left_comm (q x : ℂ), hi x hx, mul_one]
      rw [hm] at hstep
      rw [pow_succ',mul_assoc,ih,← mul_assoc,mul_comm k,mul_assoc,hstep,pow_succ]
      change (-1 : ℂ)^j * -(∫ x in a..b, _) = (-1 : ℂ)^j * -1 * (∫ x in a..b, _)
      rw [mul_neg,mul_neg_one,neg_mul]
      rfl


/-- Uniform arbitrary-order inverse-frequency decay for a slice, assuming
only finite jets of the amplitude and a smooth reciprocal on the slice. -/
theorem phase_integral_decay_of_ibp_jets
    {a b r W : ℝ} (hr : r ≠ 0) (hW : 0 ≤ W)
    {φ q : ℝ → ℝ} {h f : ℝ → ℂ}
    (hφ : ContinuousOn φ [[a,b]]) (hq : ContinuousOn q [[a,b]])
    (hφd : ∀ x ∈ Ioo (min a b) (max a b), HasDerivAt φ (q x) x)
    (hh : ContDiff ℝ ∞ h) (hf : ContDiff ℝ ∞ f)
    (hi : ∀ x ∈ [[a,b]], (q x : ℂ) * h x = 1)
    (ha : f =ᶠ[𝓝 a] (0 : ℝ → ℂ)) (hb : f =ᶠ[𝓝 b] (0 : ℝ → ℂ))
    {A B : ℕ → ℝ} (hA : ∀ i, 0 ≤ A i) (hB : ∀ i, 0 ≤ B i) (J : ℕ)
    (hfa : ∀ x ∈ [[a,b]], ∀ i ≤ J, ‖iteratedDeriv i f x‖ ≤ A i * W^i)
    (hhb : ∀ x ∈ [[a,b]], ∀ i ≤ J, ‖iteratedDeriv i h x‖ ≤ B i * W^i) :
    ‖∫ x in a..b, Complex.exp (((r : ℂ)*Complex.I) * (φ x : ℂ)) * f x‖ ≤
      |b-a| * ibpJetBudget A B J 0 * (W / |r|)^J := by
  have he := congrArg norm (phase_integral_parts_ibpAmplitude r hφ hq hφd hh hf hi ha hb J)
  simp only [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
    Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, mul_one] at he
  have hpos : 0 < |r|^J := pow_pos (abs_pos.mpr hr) _
  rw [div_pow, ← mul_div_assoc]
  apply (le_div_iff₀ hpos).mpr
  rw [mul_comm _ (|r|^J), he, mul_assoc]
  have hbound (x : ℝ) (hx : x ∈ [[a,b]]) :
      ‖ibpAmplitude h f J x‖ ≤ ibpJetBudget A B J 0 * W^J := by
    simpa only [iteratedDeriv_zero, add_zero] using
      norm_iteratedDeriv_ibpAmplitude_le hh hf hA hB hW x J
        (hfa x hx) (hhb x hx) J 0 (by simp)
  have h' := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := a) (b := b) (C := ibpJetBudget A B J 0 * W^J)
    (f := fun x => Complex.exp (((r : ℂ)*Complex.I) * (φ x : ℂ)) * ibpAmplitude h f J x)
    (by
      intro x hx
      rw [norm_mul, mul_right_comm (r : ℂ) Complex.I (φ x : ℂ), ← Complex.ofReal_mul,
        Complex.norm_exp_ofReal_mul_I, one_mul]
      exact hbound x (uIoc_subset_uIcc hx))
  simpa only [mul_comm |b-a|] using h'

end Falconer
