import Falconer.ActualZoomInverseIntegral
import Falconer.ActualPhysicalShellAssembly
import Falconer.ShellPhysicalRadial

/-! The actual residual of the positive inverse integral, with the
physical distance phase and distance weight. The analytic remainder
is first normalized, then returned to the original pair pushforward;
no assumed error function is introduced. -/
open Set MeasureTheory Filter
open scoped ENNReal BigOperators
namespace Falconer
noncomputable section

def shellPhysicalDistanceTarget (n : ℕ) (P r D : ℝ) (a : ℂ) : ℂ :=
  (((P*D)^(-(n:ℝ)/2):ℝ):ℂ)*realPhaseExp r D*a

def shellPhysicalActualResidual (n : ℕ) (P r D : ℝ) (a main : ℂ) : ℂ :=
  shellPhysicalDistanceTarget n P r D a - (((r/P)^((n:ℝ)/2):ℝ):ℂ)*main

theorem shellPhysical_normalization_exact {P r D : ℝ}
    (hP : 0<P) (hr : 0<r) (hD : 0<D) (n : ℕ) :
    (((P*D)^(-(n:ℝ)/2):ℝ):ℂ)*realPhaseExp r D =
      (((r/P)^((n:ℝ)/2):ℝ):ℂ)*zoomInverseG n (r*D) := by
  have h := physical_distance_prefactor hP hr hD n
  have hpos : 0<r*D := mul_pos hr hD
  have hpow : (P*D)^(-(n:ℝ)/2) =
      (r/P)^((n:ℝ)/2)*(r*D)^(-(n:ℝ)/2) := by
    rw [show -(n:ℝ)/2 = -((n:ℝ)/2) by ring,Real.rpow_neg hpos.le]
    rw [← h, mul_assoc,mul_inv_cancel₀ (Real.rpow_pos_of_pos hpos _).ne',mul_one]
    congr 1 <;> ring
  unfold zoomInverseG
  rw [hpow,Complex.ofReal_mul]
  have hphase : realPhaseExp (r*D) 1=realPhaseExp r D := by simp [realPhaseExp]
  rw [hphase]
  ring

theorem zoomInverseG_ne_zero (n : ℕ) {lam : ℝ} (hlam : 0<lam) :
    zoomInverseG n lam ≠ 0 := by
  unfold zoomInverseG
  exact mul_ne_zero (norm_pos_iff.mp (by rw [norm_realPhaseExp]; norm_num))
    (Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos hlam _).ne')

theorem shellPhysical_actual_residual_bound {P r D : ℝ}
    (hP : 0<P) (hr : 0<r) (hD : 0<D) (n : ℕ)
    (a main : ℂ) {d₀ B : ℝ} (hd₀ : 0<d₀) (hscale : d₀≤P*D) (hB : 0≤B)
    (herr : ‖main/zoomInverseG n (r*D)-a‖ ≤ B) :
    ‖shellPhysicalActualResidual n P r D a main‖ ≤ d₀^(-(n:ℝ)/2)*B := by
  let w := (((P*D)^(-(n:ℝ)/2):ℝ):ℂ)*realPhaseExp r D
  have hG := zoomInverseG_ne_zero n (mul_pos hr hD)
  have hw := shellPhysical_normalization_exact hP hr hD n
  have he : shellPhysicalActualResidual n P r D a main =
      -(w*(main/zoomInverseG n (r*D)-a)) := by
    unfold shellPhysicalActualResidual shellPhysicalDistanceTarget
    change w*a-(((r/P)^((n:ℝ)/2):ℝ):ℂ)*main = _
    rw [show w = _ from hw]
    field_simp
    ring
  have hwn : ‖w‖ = (P*D)^(-(n:ℝ)/2) := by
    unfold w
    rw [norm_mul,norm_realPhaseExp,mul_one,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (Real.rpow_nonneg (mul_pos hP hD).le _)]
  rw [he,norm_neg,norm_mul,hwn]
  refine (mul_le_mul_of_nonneg_left herr (by positivity)).trans ?_
  apply mul_le_mul_of_nonneg_right _ hB
  exact Real.rpow_le_rpow_of_nonpos hd₀ hscale (by
    have h : 0≤(n:ℝ) := by positivity
    linarith)

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

/-- The residual of the original endpoint-pair law at every physical
frequency has the prescribed arbitrary power saving. Inputs are
actual distance values, symbols and actual inverse angular main
sums, not an unspecified additive residual. -/
theorem shellPhysical_actual_residual_power_gain
    (ρ : Measure ℝ) [IsFiniteMeasure ρ]
    (μ : Measure X) (ν : Measure Y) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (D : X×Y → ℝ) (a : X×Y → ℂ) (main : ℝ → X×Y → ℂ)
    (J n : ℕ) {R q δ K L T amp C W M₁ M₂ P d₀ : ℝ}
    (hR : 1≤R) (hq : 0≤q) (hcontract : q≤R^(-δ))
    (hbudget : K+(L+T)/2≤δ*(J:ℝ))
    (hamp : 0≤amp) (hC : 0≤C) (hW : W^(n+2)≤R^K)
    (hP : 0<P) (hd₀ : 0<d₀) (hM₁ : 0<M₁) (hM₂ : 0<M₂)
    (hLoss : P⁻¹*ρ.real univ*((μ.real univ/M₁)*(ν.real univ/M₂))^2≤R^L)
    (hgeom : ∀ᵐ r ∂ρ, ∀ᵐ z ∂μ.prod ν,
      0<r ∧ 0<D z ∧ d₀≤P*D z ∧
      ‖main r z / zoomInverseG n (r*D z)-a z‖ ≤ C*amp*q^J*W^(n+2)) :
    P⁻¹ * (∫ r, ‖(∫ z, shellPhysicalActualResidual n P r (D z) (a z) (main r z)
      ∂μ.prod ν)/((M₁*M₂:ℝ):ℂ)‖^2 ∂ρ) ≤
      ((C*d₀^(-(n:ℝ)/2))*amp)^2*R^(-T) := by
  let E := fun r z => shellPhysicalActualResidual n P r (D z) (a z) (main r z)
  have hC' : 0≤C*d₀^(-(n:ℝ)/2) := by positivity
  have herr : ∀ᵐ r ∂ρ, ∀ᵐ z ∂μ.prod ν,
      ‖E r z‖ ≤ (C*d₀^(-(n:ℝ)/2))*amp*q^J*W^(n+2) := by
    filter_upwards [hgeom] with r hr
    filter_upwards [hr] with z hz
    have hB : 0≤C*amp*q^J*W^(n+2) := (norm_nonneg _).trans hz.2.2.2
    have hh := shellPhysical_actual_residual_bound hP hz.1 hz.2.1 n (a z) (main r z)
      hd₀ hz.2.2.1 hB hz.2.2.2
    exact hh.trans_eq (by ring)
  exact shellRadial_inverse_power_gain ρ μ ν E J n hR hq hcontract hbudget
    hamp hC' hW (inv_nonneg.mpr hP.le) hM₁ hM₂ hLoss herr

/-- Exact aggregate equality for the actual distance transform at a
physical frequency, assuming the actual kernel and angular main sum
are integrable under the original pair measure. -/
theorem shellPhysical_actual_pair_identity
    (μ : Measure X) (ν : Measure Y) (D : X×Y→ℝ) (a main : X×Y→ℂ)
    (n : ℕ) (P r M₁ M₂ : ℝ)
    (htarget : Integrable (fun z => shellPhysicalDistanceTarget n P r (D z) (a z)) (μ.prod ν))
    (hmain : Integrable main (μ.prod ν)) :
    (∫ z, shellPhysicalDistanceTarget n P r (D z) (a z) ∂μ.prod ν)/((M₁*M₂:ℝ):ℂ) =
      (((r/P)^((n:ℝ)/2):ℝ):ℂ) * ((∫ z, main z ∂μ.prod ν)/((M₁*M₂:ℝ):ℂ)) +
      (∫ z, shellPhysicalActualResidual n P r (D z) (a z) (main z) ∂μ.prod ν)/((M₁*M₂:ℝ):ℂ) := by
  unfold shellPhysicalActualResidual
  rw [integral_sub htarget (hmain.const_mul _),integral_const_mul]
  ring

end
end Falconer
