import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Tactic

/-! The exact radial kernel of the direction map obtained by normalizing
a smooth logarithm by its strictly positive metric radius. The formula
works with any scalar radius satisfying the radial derivative equation,
not only the Euclidean norm. -/
open Set Filter
open scoped Topology InnerProductSpace
namespace Falconer
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem smoothPatch_direction_differential {Log : E → E} {ρ : E → ℝ}
    {y : E} {D : E →L[ℝ] E} {R : E →L[ℝ] ℝ}
    (hLog : HasFDerivAt Log D y) (hρ : HasFDerivAt ρ R y) (hn : ρ y ≠ 0) :
    let π := fun z => (ρ z)⁻¹ • Log z
    DifferentiableAt ℝ π y ∧
    ∀ v, D v = ρ y • fderiv ℝ π y v + R v • π y := by
  let π := fun z => (ρ z)⁻¹ • Log z
  have hd : DifferentiableAt ℝ π y :=
    (hρ.differentiableAt.inv hn).smul hLog.differentiableAt
  have hne : ∀ᶠ z in 𝓝 y, ρ z ≠ 0 :=
    hρ.continuousAt.eventually_ne hn
  have heq : Log =ᶠ[𝓝 y] (fun z => ρ z • π z) := by
    filter_upwards [hne] with z hz
    simp [π, smul_smul, mul_inv_cancel₀ hz]
  have hp := (hρ.smul hd.hasFDerivAt).congr_of_eventuallyEq heq
  have hD := hLog.fderiv.symm.trans hp.fderiv
  refine ⟨hd,fun v => ?_⟩
  rw [hD]
  rfl

theorem smoothPatch_direction_kernel {Log : E → E} {ρ : E → ℝ}
    {y w : E} {D : E →L[ℝ] E} {R : E →L[ℝ] ℝ}
    (hLog : HasFDerivAt Log D y) (hρ : HasFDerivAt ρ R y) (hn : ρ y ≠ 0)
    (hD : Function.Injective D) (hDw : D w = Log y) (hRw : R w = ρ y) :
    LinearMap.ker (fderiv ℝ (fun z => (ρ z)⁻¹ • Log z) y).toLinearMap = ℝ ∙ w := by
  let π := fun z => (ρ z)⁻¹ • Log z
  let P := fderiv ℝ π y
  obtain ⟨_,h⟩ := smoothPatch_direction_differential hLog hρ hn
  change LinearMap.ker P.toLinearMap = ℝ ∙ w
  have hw : P w = 0 := by
    have he := h w
    change D w = ρ y • P w + R w • π y at he
    rw [hDw,hRw] at he
    have hs : ρ y • π y = Log y := by simp [π,smul_smul,mul_inv_cancel₀ hn]
    rw [hs] at he
    have hz : ρ y • P w = 0 := by
      have := congrArg (fun z : E => z - Log y) he
      simpa using this.symm
    exact (smul_eq_zero.mp hz).resolve_left hn
  ext v
  change P v = 0 ↔ v ∈ ℝ ∙ w
  constructor
  · intro hz
    have hv := h v
    change D v = ρ y • P v + R v • π y at hv
    rw [hz,smul_zero,zero_add] at hv
    apply Submodule.mem_span_singleton.mpr
    refine ⟨R v * (ρ y)⁻¹, hD ?_⟩
    rw [map_smul,hDw,hv]
    simp [π,smul_smul]
  · intro hv
    obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp hv
    rw [←hc,map_smul,hw,smul_zero]

/-- In the metric Gauss law the derivative in the unnormalized terminal
velocity equals the radius, as needed by the direction kernel theorem. -/
theorem smoothPatch_metric_radius_radial {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (G : F →L[ℝ] F) (w : F) {ρ : ℝ} (hρ : ρ ≠ 0)
    (hunit : ⟪G (ρ⁻¹ • w),ρ⁻¹ • w⟫_ℝ = 1) :
    innerSL ℝ (G (ρ⁻¹ • w)) w = ρ := by
  have he : w = ρ • (ρ⁻¹ • w) := by simp [smul_smul,mul_inv_cancel₀ hρ]
  change ⟪G (ρ⁻¹ • w),w⟫_ℝ = ρ
  calc
    _ = ⟪G (ρ⁻¹ • w),ρ • (ρ⁻¹ • w)⟫_ℝ := by rw [←he]
    _ = ρ := by rw [real_inner_smul_right,hunit,mul_one]

/-- For a genuine local inverse, injectivity of the logarithm derivative
is derived by differentiating the inverse equation. Thus a metric Gauss
unit terminal field and the actual radial identity imply the exact
joining-line kernel, not a separately assumed rank condition. -/
theorem smoothPatch_direction_kernel_of_local_inverse
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (Exp Log : F → F) (ρ : F → ℝ) (G : F →L[ℝ] F)
    (y w : F) (A B : F →L[ℝ] F)
    (hExp : HasFDerivAt Exp A (Log y))
    (hLog : HasFDerivAt Log B y)
    (hlocal : ∀ᶠ z in 𝓝 y, Exp (Log z) = z)
    (hn : ρ y ≠ 0)
    (hρ : HasFDerivAt ρ (innerSL ℝ (G ((ρ y)⁻¹ • w))) y)
    (hunit : ⟪G ((ρ y)⁻¹ • w),(ρ y)⁻¹ • w⟫_ℝ = 1)
    (hrad : B w = Log y) :
    LinearMap.ker (fderiv ℝ (fun z => (ρ z)⁻¹ • Log z) y).toLinearMap = ℝ ∙ w := by
  have hd := (hExp.comp y hLog).congr_of_eventuallyEq
    (hlocal.mono (fun z hz => hz.symm) :
      (fun z : F => z) =ᶠ[𝓝 y] Exp ∘ Log)
  have he := hd.unique (hasFDerivAt_id y)
  have hi : Function.Injective B := by
    intro u v huv
    have hu := congrArg (fun L : F →L[ℝ] F => L u) he
    have hv := congrArg (fun L : F →L[ℝ] F => L v) he
    change A (B u) = u at hu
    change A (B v) = v at hv
    rw [huv] at hu
    exact hu.symm.trans hv
  exact smoothPatch_direction_kernel hLog hρ hn hi hrad
    (smoothPatch_metric_radius_radial G w hn hunit)

end Falconer
