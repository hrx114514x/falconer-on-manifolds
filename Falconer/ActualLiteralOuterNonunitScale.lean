import Falconer.ActualShellTargetEnergy
import Falconer.ActualBModelScalePacket
open Set MeasureTheory
open scoped ENNReal
namespace Falconer
noncomputable section
variable {X Y:Type*} [MeasurableSpace X] [MeasurableSpace Y]
/-- Changing only the fixed positive parent normalization of the
genuine physical A target leaves its original phase unchanged and
multiplies the complex aggregate by an explicit constant. -/
theorem shellPhysicalTargetAggregate_parent_scale
    (μ:Measure X) (ν:Measure Y) (D:X×Y→ℝ) (b:X×Y→ℂ) (n:ℕ)
    {P:ℝ} (hP:0<P) (hD:∀ᵐ x ∂μ.prod ν,0≤D x) (r:ℝ) :
    shellPhysicalTargetAggregate μ ν D b n P r =
      ((P^(-(n:ℝ)/2):ℝ):ℂ)*shellPhysicalTargetAggregate μ ν D b n 1 r := by
  unfold shellPhysicalTargetAggregate
  rw [←integral_const_mul]
  apply integral_congr_ae
  filter_upwards [hD] with z hz
  unfold shellPhysicalDistanceTarget
  rw [Real.mul_rpow hP.le hz,one_mul,Complex.ofReal_mul]
  ring
/-- The physical shell parent prefactor and target weight yield
P^{-d} exactly for d=n+1. No radial-frequency or mass normalization
is altered. -/
theorem shellPhysicalTargetEnergy_parent_scale
    (μ:Measure X) (ν:Measure Y) (D:X×Y→ℝ) (b:X×Y→ℂ) (n:ℕ)
    {P R:ℝ} (hP:0<P) (hD:∀ᵐ x ∂μ.prod ν,0≤D x) :
    ENNReal.ofReal P⁻¹*(∫⁻ r in Icc (R/2) (2*R),
      ‖shellPhysicalTargetAggregate μ ν D b n P r‖ₑ^2) =
    ENNReal.ofReal (P^(-(n:ℝ)-1))*(∫⁻ r in Icc (R/2) (2*R),
      ‖shellPhysicalTargetAggregate μ ν D b n 1 r‖ₑ^2) := by
  have hn : ‖((P^(-(n:ℝ)/2):ℝ):ℂ)‖ₑ^2=ENNReal.ofReal (P^(-(n:ℝ))) := by
    rw [←ofReal_norm_eq_enorm,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.rpow_nonneg hP.le _),
      ←ENNReal.ofReal_pow (by positivity),←Real.rpow_natCast,←Real.rpow_mul hP.le]
    congr 2
    push_cast
    ring
  simp_rw [shellPhysicalTargetAggregate_parent_scale μ ν D b n hP hD,enorm_mul,mul_pow,hn]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  rw [←mul_assoc,←ENNReal.ofReal_mul (by positivity),←Real.rpow_neg_one,←Real.rpow_add hP]
  congr 1
  ring
/-- Exact fixed-parent correction of the outer model coefficient.
The original mass increments I_j remain unchanged. Adjust only the
physical volume scale exponent by log_R P^{-d}; the coefficient
then carries the same P^{-d} that appears in the left A energy. -/
theorem actualLiteralOuter_nonunit_model_scale
    (d:ℕ) {R P dstep childScale I₁ I₂ A₁ A₂ : ℝ}
    (hR:1<R) (hP:0<P) (hchild:0<childScale)
    (hScale:R^dstep*childScale=R^d)
    (hA₁:A₁=I₁-dstep/2) (hA₂:A₂=I₂-dstep/2) :
    ∃ s A₁' A₂', R^s*childScale=(R/P)^d ∧
      A₁'=I₁-s/2 ∧ A₂'=I₂-s/2 ∧
      ∀ t:ℝ,R^(-A₁'-A₂'+t)=P^(-(d:ℝ))*R^(-A₁-A₂+t) := by
  let x := -(d:ℝ)*Real.log P/Real.log R
  have hRp:0<R := zero_lt_one.trans hR
  have hlog:Real.log R≠0 := (Real.log_pos hR).ne'
  have hx : R^x=P^(-(d:ℝ)) := by
    rw [Real.rpow_def_of_pos hRp,Real.rpow_def_of_pos hP]
    congr 1
    unfold x
    field_simp
    ring
  refine ⟨dstep+x,I₁-(dstep+x)/2,I₂-(dstep+x)/2,?_,rfl,rfl,?_⟩
  · rw [Real.rpow_add hRp,show R^dstep*R^x*childScale=R^x*(R^dstep*childScale) by ring,hScale,hx,
      Real.rpow_neg hP.le,Real.rpow_natCast,div_pow,div_eq_mul_inv,mul_comm]
  · intro t
    have hE : -(I₁-(dstep+x)/2)-(I₂-(dstep+x)/2)+t=x+(-A₁-A₂+t) := by rw [hA₁,hA₂]; ring
    rw [hE,Real.rpow_add hRp,hx]
end
end Falconer
