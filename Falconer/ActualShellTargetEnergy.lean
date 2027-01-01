import Falconer.ActualShellResidualLIntegral
import Falconer.ActualShellCellEnergy

open Set MeasureTheory Filter
open scoped ENNReal
namespace Falconer
noncomputable section
variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

def shellPhysicalTargetAggregate (μ : Measure X) (ν : Measure Y)
    (D : X×Y→ℝ) (a : X×Y→ℂ) (n : ℕ) (P r : ℝ) : ℂ :=
  ∫ z, shellPhysicalDistanceTarget n P r (D z) (a z) ∂μ.prod ν

theorem shellPhysical_target_aggregate_measurable
    (μ : Measure X) (ν : Measure Y) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (D : X×Y→ℝ) (a : X×Y→ℂ) (hD : Measurable D) (ha : Measurable a)
    (n : ℕ) (P : ℝ) :
    Measurable (shellPhysicalTargetAggregate μ ν D a n P) := by
  have H : Measurable (fun z : ℝ×(X×Y) => shellPhysicalDistanceTarget n P z.1 (D z.2) (a z.2)) := by
    unfold shellPhysicalDistanceTarget realPhaseExp
    fun_prop
  exact H.stronglyMeasurable.integral_prod_right'.measurable

theorem shellPhysical_target_aggregate_integrable
    (μ : Measure X) (ν : Measure Y) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (D : X×Y→ℝ) (a : X×Y→ℂ) (hD : Measurable D) (ha : Measurable a)
    (n : ℕ) {P d₀ amp : ℝ} (hP : 0<P) (hd₀ : 0<d₀) (hamp : 0≤amp)
    (hbound : ∀ᵐ z ∂μ.prod ν, d₀≤P*D z ∧ ‖a z‖≤amp) (r : ℝ) :
    Integrable (fun z => shellPhysicalDistanceTarget n P r (D z) (a z)) (μ.prod ν) := by
  refine (integrable_const (d₀^(-(n:ℝ)/2)*amp)).mono' ?_ ?_
  · apply Measurable.aestronglyMeasurable
    unfold shellPhysicalDistanceTarget realPhaseExp
    fun_prop
  · filter_upwards [hbound] with z hz
    unfold shellPhysicalDistanceTarget
    rw [norm_mul,norm_mul,norm_realPhaseExp,mul_one,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (Real.rpow_nonneg (by linarith [hz.1]) _)]
    exact mul_le_mul (Real.rpow_le_rpow_of_nonpos hd₀ hz.1 (by linarith [Nat.cast_nonneg (α:=ℝ) n])) hz.2
      (norm_nonneg _) (Real.rpow_nonneg hd₀.le _)

/-- Final physical shell bound with the actual pointwise inverse
remainder. The positive main integral is already exactly the original
pair angular integral by the verified finite kernel identity.
The prefactor is the reciprocal physical parent scale. -/
theorem shellPhysical_target_energy
    (μ : Measure X) (ν : Measure Y) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (D : X×Y→ℝ) (a : X×Y→ℂ) (hD : Measurable D) (ha : Measurable a)
    (main : ℝ→X×Y→ℂ) (M : ℝ→ℂ) (hM : Measurable M)
    (J n : ℕ) {P V : ℝ} (hP : 0<P) (hV : 0<V)
    (Ψ : ℝ→ℝ) (hΨ : Measurable Ψ) (hΨone : ∀ r∈Icc (1/2:ℝ) 2, 1≤Ψ r)
    (hmain : ∀ r∈Icc (V/2) (2*V), Integrable (main r) (μ.prod ν))
    (hMeq : ∀ r∈Icc (V/2) (2*V), M r = ∫ z, main r z ∂μ.prod ν)
    (H : ℝ≥0∞) (hH : (∫⁻ r, ‖M r‖ₑ^2 ∂(volume.withDensity fun r => ENNReal.ofReal (Ψ (r/V))))≤H)
    {R q δ K L T amp C W d₀ : ℝ}
    (hR : 1≤R) (hq : 0≤q) (hcontract : q≤R^(-δ))
    (hbudget : K+(L+T)/2≤δ*(J:ℝ))
    (hamp : 0≤amp) (hC : 0≤C) (hW : W^(n+2)≤R^K)
    (hd₀ : 0<d₀)
    (hLoss : P⁻¹*(volume.restrict (Icc (V/2) (2*V))).real univ*
      ((μ.real univ)*(ν.real univ))^2≤R^L)
    (hbound : ∀ᵐ z ∂μ.prod ν, d₀≤P*D z ∧ ‖a z‖≤amp)
    (hgeom : ∀ᵐ r ∂volume.restrict (Icc (V/2) (2*V)), ∀ᵐ z ∂μ.prod ν,
      0<r ∧ 0<D z ∧ d₀≤P*D z ∧
      ‖main r z / zoomInverseG n (r*D z)-a z‖ ≤ C*amp*q^J*W^(n+2)) :
    ENNReal.ofReal P⁻¹*(∫⁻ r in Icc (V/2) (2*V), ‖shellPhysicalTargetAggregate μ ν D a n P r‖ₑ^2) ≤
      2*(ENNReal.ofReal ((2:ℝ)^n*((V/P)^(n+1)/V))*H+
        ENNReal.ofReal (((C*d₀^(-(n:ℝ)/2))*amp)^2*R^(-T))) := by
  let F := shellPhysicalTargetAggregate μ ν D a n P
  let E := fun r => F r - (((r/P)^((n:ℝ)/2):ℝ):ℂ)*M r
  have hF := shellPhysical_target_aggregate_measurable μ ν D a hD ha n P
  have hE : Measurable E := by
    unfold E
    exact hF.sub ((Complex.continuous_ofReal.measurable.comp ((measurable_id.div_const _).pow_const _)).mul hM)
  have heq : ∀ r∈Icc (V/2) (2*V), F r = (((r/P)^((n:ℝ)/2):ℝ):ℂ)*M r+E r := by
    intro r hr
    unfold E
    ring
  let ρ := volume.restrict (Icc (V/2) (2*V))
  letI : IsFiniteMeasure ρ := ⟨by simp [ρ,(isCompact_Icc (a:=V/2) (b:=2*V)).measure_lt_top]⟩
  have heq' : ∀ᵐ r ∂ρ, E r = ∫ z, shellPhysicalActualResidual n P r (D z) (a z) (main r z) ∂μ.prod ν := by
    filter_upwards [ae_restrict_mem (μ:=volume) (s:=Icc (V/2) (2*V)) measurableSet_Icc] with r hr
    unfold E F shellPhysicalTargetAggregate shellPhysicalActualResidual
    rw [integral_sub (shellPhysical_target_aggregate_integrable μ ν D a hD ha n hP hd₀ hamp hbound r)
      ((hmain r hr).const_mul _), integral_const_mul,hMeq r hr]
  have herr := shellPhysical_actual_residual_lintegral_gain ρ μ ν D a main E hE J n hR hq hcontract hbudget hamp hC hW hP hd₀ hLoss hgeom heq'
  exact physical_shell_energy_assembly hP hV n Ψ hΨ hΨone F M E hM hE heq H _ hH herr

end
end Falconer
