import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

/-! The charged-patch shell budget, including the error from frequency
smoothing and the exact rescaling of the real radial interval. -/
open Set MeasureTheory
namespace Falconer

theorem smoothPatch_operator_exponent
    (R k s A B C : ℝ) (hR : 0 < R) :
    A*R^(-k) * (B*R^(k-s)) * (C*R^(k-s)) =
      (A*B*C)*R^(k-2*s) := by
  rw [show k-2*s = -k+(k-s)+(k-s) by ring,
    Real.rpow_add hR,Real.rpow_add hR]
  ring

theorem smoothPatch_radial_shell_budget
    (f g : ℝ → ℂ) (R k s ℓ A B : ℝ) (hR : 1 ≤ R)
    (_hA : 0 ≤ A) (hB : 0 ≤ B) (hℓ : -2*ℓ ≤ k-2*s)
    (hf : ContinuousOn f (Icc (R/2) (2*R)))
    (hg : ContinuousOn g (Icc ((1:ℝ)/2) 2))
    (happrox : ∫ τ in ((1:ℝ)/2)..2, ‖g τ‖^2 ≤ A*R^(k-2*s))
    (herr : ∀ τ ∈ Icc ((1:ℝ)/2) 2, ‖f (R*τ)-g τ‖ ≤ B*R^(-ℓ)) :
    (∫ r in (R/2)..(2*R), ‖f r‖^2) ≤ (2*A+3*B^2)*R^(k+1-2*s) := by
  have hp : 0 < R := by linarith
  let F : ℝ → ℝ := fun τ => ‖f (R*τ)‖^2
  let P : ℝ → ℝ := fun τ => 2*‖g τ‖^2+2*(B*R^(-ℓ))^2
  have hFc : ContinuousOn F (Icc ((1:ℝ)/2) 2) := by
    apply ContinuousOn.pow
    apply ContinuousOn.norm
    exact hf.comp (continuous_const.mul continuous_id).continuousOn (by
      intro τ hτ
      exact ⟨by nlinarith [hτ.1],by nlinarith [hτ.2]⟩)
  have hPc : ContinuousOn P (Icc ((1:ℝ)/2) 2) := by
    exact (continuous_const.continuousOn.mul (hg.norm.pow _)).add continuousOn_const
  have hInt : ∫ τ in ((1:ℝ)/2)..2,F τ ≤ ∫ τ in ((1:ℝ)/2)..2,P τ := by
    apply intervalIntegral.integral_mono_on (by norm_num)
      (hFc.intervalIntegrable_of_Icc (by norm_num))
      (hPc.intervalIntegrable_of_Icc (by norm_num))
    intro τ hτ
    dsimp [F,P]
    have htri : ‖f (R*τ)‖ ≤ ‖g τ‖ + B*R^(-ℓ) := by
      calc
        _ = ‖g τ+(f (R*τ)-g τ)‖ := by congr 1; abel
        _ ≤ _ := (norm_add_le _ _).trans (add_le_add_left (herr τ hτ) _)
    have hnon : 0 ≤ B*R^(-ℓ) := by positivity
    have hsq := pow_le_pow_left₀ (norm_nonneg (f (R*τ))) htri 2
    nlinarith [sq_nonneg (‖g τ‖-B*R^(-ℓ))]
  have hgInt : IntervalIntegrable (fun τ => ‖g τ‖^2) volume ((1:ℝ)/2) 2 :=
    (hg.norm.pow _).intervalIntegrable_of_Icc (by norm_num)
  have hP : ∫ τ in ((1:ℝ)/2)..2, P τ ≤ (2*A+3*B^2)*R^(k-2*s) := by
    dsimp [P]
    rw [intervalIntegral.integral_add (hgInt.const_mul _) (intervalIntegrable_const),
      intervalIntegral.integral_const_mul,intervalIntegral.integral_const]
    simp only [smul_eq_mul]
    have hh : (B*R^(-ℓ))^2 ≤ B^2*R^(k-2*s) := by
      rw [mul_pow, show (R^(-ℓ))^2 = R^(-ℓ*2) by rw [← Real.rpow_natCast, ← Real.rpow_mul hp.le]; norm_num]
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg B)
      apply Real.rpow_le_rpow_of_exponent_le hR
      linarith
    nlinarith
  have hchange : R * (∫ τ in ((1:ℝ)/2)..2,F τ) =
      (∫ r in (R/2)..(2*R), ‖f r‖^2) := by
    simpa [F,mul_comm R,div_eq_mul_inv,smul_eq_mul,mul_left_comm,mul_assoc] using
      (intervalIntegral.smul_integral_comp_mul_left (f := fun r : ℝ => ‖f r‖^2)
        (a := ((1:ℝ)/2)) (b := 2) R)
  calc
    _ = _ := hchange.symm
    _ ≤ R*((2*A+3*B^2)*R^(k-2*s)) :=
      mul_le_mul_of_nonneg_left (hInt.trans hP) hp.le
    _ = _ := by
      rw [show k+1-2*s = 1+(k-2*s) by ring,Real.rpow_add hp,Real.rpow_one]
      ring
end Falconer
