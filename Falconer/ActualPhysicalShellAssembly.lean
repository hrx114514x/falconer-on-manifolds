import Falconer.ActualSeparatedDerivativeAssembly
import Falconer.ShellPhysicalRadial

/-! The physical shell energy is the normalized independent-angle
energy with its radial weight, plus the single integrated residual.
The radial factor is extracted before coefficient separation. -/
open Set MeasureTheory
open scoped ENNReal BigOperators
namespace Falconer
noncomputable section

theorem physical_shell_lintegral_weight
    {P V : ℝ} (hP : 0 < P) (hV : 0 < V) (n : ℕ)
    (Ψ : ℝ → ℝ) (hΨ : Measurable Ψ) (hΨone : ∀ r ∈ Icc (1/2:ℝ) 2, 1 ≤ Ψ r)
    (f : ℝ → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ r in Icc (V/2) (2*V), ENNReal.ofReal (P⁻¹*(r/P)^n)*f r) ≤
      ENNReal.ofReal ((2:ℝ)^n*((V/P)^(n+1)/V)) *
        (∫⁻ r, f r ∂(volume.withDensity (fun r => ENNReal.ofReal (Ψ (r/V))))) := by
  let c := (2:ℝ)^n*((V/P)^(n+1)/V)
  let ρ := volume.restrict (Icc (V/2) (2*V))
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have hweight : Measurable (fun r => ENNReal.ofReal (Ψ (r/V))) :=
    ENNReal.measurable_ofReal.comp (hΨ.comp (measurable_id.div_const _))
  rw [lintegral_withDensity_eq_lintegral_mul _ hweight hf,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine le_trans ?_ (lintegral_mono' (Measure.restrict_le_self (μ := volume) (s := Icc (V/2) (2*V))) (fun _ => le_rfl))
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Icc] with r hr
  have hr' : r/V ∈ Icc (1/2:ℝ) 2 :=
    ⟨(le_div_iff₀ hV).mpr (by linarith [hr.1]),(div_le_iff₀ hV).mpr hr.2⟩
  have hle := physical_radial_weight_shell_le hP hV (show 0 ≤ r by linarith [hr.1]) hr.2 (hΨone _ hr') n
  have H := ENNReal.ofReal_le_ofReal hle
  change ENNReal.ofReal (P⁻¹*(r/P)^n) ≤ ENNReal.ofReal (c*Ψ (r/V)) at H
  rw [ENNReal.ofReal_mul hc] at H
  change ENNReal.ofReal (P⁻¹*(r/P)^n)*f r ≤ ENNReal.ofReal c*(ENNReal.ofReal (Ψ (r/V))*f r)
  exact (mul_le_mul_right' H _).trans_eq (by rw [mul_assoc])

/-- Physical shell energy estimate after the finite separated sum
has been bounded with the full-shell cutoff Ψ. The exact normalized
prefactor is paid once and the error is not multiplied by it again. -/
theorem physical_shell_energy_assembly
    {P V : ℝ} (hP : 0 < P) (hV : 0 < V) (n : ℕ)
    (Ψ : ℝ → ℝ) (hΨ : Measurable Ψ) (hΨone : ∀ r ∈ Icc (1/2:ℝ) 2, 1 ≤ Ψ r)
    (F M E : ℝ → ℂ) (hM : Measurable M) (hE : Measurable E)
    (heq : ∀ r ∈ Icc (V/2) (2*V),
      F r = (((r/P)^((n:ℝ)/2):ℝ):ℂ)*M r+E r)
    (C err : ℝ≥0∞)
    (hC : (∫⁻ r, ‖M r‖ₑ^2 ∂(volume.withDensity (fun r => ENNReal.ofReal (Ψ (r/V))))) ≤ C)
    (herr : ENNReal.ofReal P⁻¹ * (∫⁻ r in Icc (V/2) (2*V), ‖E r‖ₑ^2) ≤ err) :
    ENNReal.ofReal P⁻¹ * (∫⁻ r in Icc (V/2) (2*V), ‖F r‖ₑ^2) ≤
      2*(ENNReal.ofReal ((2:ℝ)^n*((V/P)^(n+1)/V))*C+err) := by
  let ρ := volume.restrict (Icc (V/2) (2*V))
  let w : ℝ → ℝ≥0∞ := fun r => ENNReal.ofReal ((r/P)^n)
  have hw : Measurable w := ENNReal.measurable_ofReal.comp ((measurable_id.div_const _).pow_const _)
  have hpoint : ∀ᵐ r ∂ρ, ‖F r‖ₑ^2 ≤ 2*(w r*‖M r‖ₑ^2+‖E r‖ₑ^2) := by
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Icc] with r hr
    have hrp : 0 ≤ r/P := div_nonneg (by linarith [hr.1]) hP.le
    rw [heq r hr]
    refine (enorm_add_sq_le_two _ _).trans_eq ?_
    rw [enorm_mul,mul_pow,← ofReal_norm_eq_enorm,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (Real.rpow_nonneg hrp _),← ENNReal.ofReal_pow (Real.rpow_nonneg hrp _),
      ← Real.rpow_mul_natCast hrp]
    have hexp : (n:ℝ)/2*2 = n := by ring
    norm_num only [Nat.cast_ofNat] at *
    rw [hexp,Real.rpow_natCast]
  refine (mul_le_mul_left' (lintegral_mono_ae hpoint) _).trans ?_
  rw [lintegral_const_mul' _ _ (by simp),
    lintegral_add_left (hw.mul (hM.enorm.pow_const _))]
  have hW : ENNReal.ofReal P⁻¹ * (∫⁻ r, w r*‖M r‖ₑ^2 ∂ρ) ≤
      ENNReal.ofReal ((2:ℝ)^n*((V/P)^(n+1)/V))*C := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    have hh : (fun r => ENNReal.ofReal P⁻¹*(w r*‖M r‖ₑ^2)) =
        fun r => ENNReal.ofReal (P⁻¹*(r/P)^n)*‖M r‖ₑ^2 := by
      funext r
      rw [ENNReal.ofReal_mul (inv_nonneg.mpr hP.le),mul_assoc]
    rw [hh]
    exact (physical_shell_lintegral_weight hP hV n Ψ hΨ hΨone _ (hM.enorm.pow_const _)).trans
      (mul_le_mul_left' hC _)
  rw [mul_left_comm,mul_add]
  exact mul_le_mul_left' (add_le_add hW herr) _

end
end Falconer
