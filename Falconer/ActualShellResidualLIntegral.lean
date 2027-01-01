import Falconer.ActualShellInverseResidual
import Falconer.ActualPhysicalShellAssembly
open Set MeasureTheory Filter
open scoped ENNReal
namespace Falconer
noncomputable section
variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

/-- The physical residual estimate in the nonnegative energy convention
used by the independent-angle bound. The integrability needed to
convert the real L² integral is proved from the actual pointwise error. -/
theorem shellPhysical_actual_residual_lintegral_gain
    (ρ : Measure ℝ) [IsFiniteMeasure ρ]
    (μ : Measure X) (ν : Measure Y) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (D : X×Y→ℝ) (a : X×Y→ℂ) (main : ℝ→X×Y→ℂ)
    (E : ℝ→ℂ) (hE : Measurable E)
    (J n : ℕ) {R q δ K L T amp C W P d₀ : ℝ}
    (hR : 1≤R) (hq : 0≤q) (hcontract : q≤R^(-δ))
    (hbudget : K+(L+T)/2≤δ*(J:ℝ))
    (hamp : 0≤amp) (hC : 0≤C) (hW : W^(n+2)≤R^K)
    (hP : 0<P) (hd₀ : 0<d₀)
    (hLoss : P⁻¹*ρ.real univ*((μ.real univ)*(ν.real univ))^2≤R^L)
    (hgeom : ∀ᵐ r ∂ρ, ∀ᵐ z ∂μ.prod ν,
      0<r ∧ 0<D z ∧ d₀≤P*D z ∧
      ‖main r z / zoomInverseG n (r*D z)-a z‖ ≤ C*amp*q^J*W^(n+2))
    (heq : ∀ᵐ r ∂ρ, E r = ∫ z, shellPhysicalActualResidual n P r (D z) (a z) (main r z) ∂μ.prod ν) :
    ENNReal.ofReal P⁻¹*(∫⁻ r, ‖E r‖ₑ^2 ∂ρ) ≤
      ENNReal.ofReal (((C*d₀^(-(n:ℝ)/2))*amp)^2*R^(-T)) := by
  let B := d₀^(-(n:ℝ)/2)*(C*amp*q^J*W^(n+2))
  have hpoint : ∀ᵐ r ∂ρ, ‖E r‖ ≤ (μ.prod ν).real univ*B := by
    filter_upwards [hgeom,heq] with r hr her
    rw [her]
    rw [mul_comm]
    apply norm_integral_le_of_norm_le_const
    filter_upwards [hr] with z hz
    exact shellPhysical_actual_residual_bound hP hz.1 hz.2.1 n (a z) (main r z) hd₀ hz.2.2.1
      ((norm_nonneg _).trans hz.2.2.2) hz.2.2.2
  have hInt : Integrable (fun r => ‖E r‖^2) ρ := by
    apply (integrable_const (((μ.prod ν).real univ*B)^2)).mono'
      ((hE.norm.pow_const _).aestronglyMeasurable)
    filter_upwards [hpoint] with r hr
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) hr 2
  have hreal := shellPhysical_actual_residual_power_gain ρ μ ν D a main J n hR hq hcontract hbudget hamp hC hW
    hP hd₀ (show (0:ℝ)<1 by norm_num) (show (0:ℝ)<1 by norm_num) (by simpa using hLoss) hgeom
  simp only [one_mul,Complex.ofReal_one,div_one] at hreal
  have hreal' : P⁻¹*(∫ r, ‖E r‖^2 ∂ρ) ≤ ((C*d₀^(-(n:ℝ)/2))*amp)^2*R^(-T) := by
    rw [integral_congr_ae (heq.mono (fun _ h => congrArg (fun x => ‖x‖^2) h))]
    exact hreal
  have H := ENNReal.ofReal_le_ofReal hreal'
  rw [ENNReal.ofReal_mul (inv_nonneg.mpr hP.le),ofReal_integral_eq_lintegral_ofReal hInt
    (Eventually.of_forall (fun _ => sq_nonneg _))] at H
  simp_rw [ENNReal.ofReal_pow (norm_nonneg _),ofReal_norm_eq_enorm] at H
  exact H

end
end Falconer
