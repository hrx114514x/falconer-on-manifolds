import Falconer.ActualGraphShellEnergyBridge
import Falconer.ActualBNormalizedShellEnergy

open Set MeasureTheory Metric Filter
open scoped ENNReal ContDiff
namespace Falconer
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]

/-- Exact quadratic change of model normalization on the same
positive graph energy, not a change of source measure. -/
theorem actualGraphChild_model_change {S : Set E}
    (Ψ : ℝ×(E×E)→ℝ) (a R : ℝ)
    (μ ν : Measure S) (b₁ b₂ : DirectionSphere E→S→ℂ)
    (α : Measure (ActualGraphAngles E)) {M M' : ℝ} (hM : 0<M) (hM' : 0<M') (P : ℝ) :
    P*(∫ z, ‖actualGraphChild Ψ a R μ ν b₁ b₂ z/(M:ℂ)‖^2 ∂actualGraphParameterMeasure α) =
      (M'/M)^2*(P*(∫ z, ‖actualGraphChild Ψ a R μ ν b₁ b₂ z/(M':ℂ)‖^2 ∂actualGraphParameterMeasure α)) := by
  have hEq (z : ActualGraphAngles E×ℝ) :
      ‖actualGraphChild Ψ a R μ ν b₁ b₂ z/(M:ℂ)‖^2 =
        (M'/M)^2 * ‖actualGraphChild Ψ a R μ ν b₁ b₂ z/(M':ℂ)‖^2 := by
    rw [norm_div,norm_div,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,
      abs_of_pos hM,abs_of_pos hM']
    field_simp <;> ring
  simp_rw [hEq]
  rw [integral_const_mul]
  ring

/-- Transfer the actual B high/direct bound, stated using the actual
parent mass convention, to model-normalized angular energies. If
both parent and child use the same actual/model ratio, the principal
coefficient is completely unchanged; only the residual pays that
ratio. -/
theorem actualGraph_high_direct_model_transfer {S : Set E} {I : Type}
    (s : Finset I) (Ψ : ℝ×(E×E)→ℝ) (a R : ℝ)
    (μ ν : Measure S) (b₁ b₂ : DirectionSphere E→S→ℂ)
    (μc νc : I→Measure S) (f g : I→DirectionSphere E→S→ℂ)
    (α : Measure (ActualGraphAngles E))
    {M M' m m' Pscale Cscale coeff H err K : ℝ}
    (hM : 0<M) (hM' : 0<M') (hm : 0 < m) (hm' : 0 < m')
    (hPscale : 0≤Pscale) (hCscale : 0≤Cscale) (hcoeff : 0≤coeff)
    (hH : 0≤H) (herr : 0≤err) (hK : 0≤K)
    (hratio : M'/M=m'/m) (hKrat : M'/M≤K)
    (hChild : ∀ i∈s, Cscale*(∫ z, ‖actualGraphChild Ψ a R (μc i) (νc i) (f i) (g i) z/(m:ℂ)‖^2
      ∂actualGraphParameterMeasure α)≤H)
    (hB : ∀ B≥(0:ℝ),
      (∀ i∈s,Cscale*(∫ z, ‖actualGraphChild Ψ a R (μc i) (νc i) (f i) (g i) z/(m':ℂ)‖^2
        ∂actualGraphParameterMeasure α)≤B) →
      Pscale*(∫ z, ‖actualGraphChild Ψ a R μ ν b₁ b₂ z/(M':ℂ)‖^2
        ∂actualGraphParameterMeasure α)≤coeff*B+err) :
    Pscale*(∫ z, ‖actualGraphChild Ψ a R μ ν b₁ b₂ z/(M:ℂ)‖^2
      ∂actualGraphParameterMeasure α)≤coeff*H+K^2*err := by
  let k := (M'/M)^2
  have hk : 0<k := by dsimp [k]; positivity
  have hkK : k≤K^2 := pow_le_pow_left₀ (by positivity) hKrat 2
  have hChild' (i) (hi : i∈s) : Cscale*(∫ z,
      ‖actualGraphChild Ψ a R (μc i) (νc i) (f i) (g i) z/(m':ℂ)‖^2
        ∂actualGraphParameterMeasure α)≤H/k := by
    have H' := hChild i hi
    rw [actualGraphChild_model_change Ψ a R (μc i) (νc i) (f i) (g i) α hm hm' Cscale,←hratio] at H'
    exact (le_div_iff₀ hk).mpr (by simpa [k,mul_comm] using H')
  have HB := hB (H/k) (by positivity) hChild'
  rw [actualGraphChild_model_change Ψ a R μ ν b₁ b₂ α hM hM' Pscale]
  change k*_≤_
  calc
    _ ≤ k*(coeff*(H/k)+err) := mul_le_mul_of_nonneg_left HB hk.le
    _ = coeff*H+k*err := by field_simp [hk.ne']; ring
    _ ≤ _ := add_le_add_left (mul_le_mul_of_nonneg_right hkK herr) _
end
end Falconer
