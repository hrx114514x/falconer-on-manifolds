import Falconer.SmoothPatchAdjoint

/-! The genuine oscillatory operator and its adjoint kernel have a single
phase difference and a product cutoff. No absolute values are introduced
before the oscillatory integration. -/
open Set MeasureTheory
open scoped ComplexConjugate
namespace Falconer
variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

noncomputable def smoothPatchOscillatoryAmplitude
    (r : ℝ) (φ : Y × X → ℝ) (a : Y × X → ℂ) (q : Y × X) : ℂ :=
  Complex.exp (((-r : ℝ) : ℂ)*Complex.I*(φ q : ℂ)) * a q

theorem smoothPatch_oscillatoryAmplitude_measurable
    (r : ℝ) (φ : Y × X → ℝ) (a : Y × X → ℂ)
    (hφ : Measurable φ) (ha : Measurable a) :
    Measurable (smoothPatchOscillatoryAmplitude r φ a) := by
  unfold smoothPatchOscillatoryAmplitude
  fun_prop

theorem smoothPatch_oscillatoryAmplitude_norm
    (r : ℝ) (φ : Y × X → ℝ) (a : Y × X → ℂ) (q : Y × X) :
    ‖smoothPatchOscillatoryAmplitude r φ a q‖ = ‖a q‖ := by
  unfold smoothPatchOscillatoryAmplitude
  rw [norm_mul, mul_right_comm ((-r : ℝ) : ℂ) Complex.I,
    ← Complex.ofReal_mul, Complex.norm_exp_ofReal_mul_I, one_mul]

theorem smoothPatch_oscillatoryAmplitude_zero
    (r : ℝ) (φ : Y × X → ℝ) (a : Y × X → ℂ) (q : Y × X)
    (ha : a q = 0) : smoothPatchOscillatoryAmplitude r φ a q = 0 := by
  simp [smoothPatchOscillatoryAmplitude,ha]

theorem smoothPatch_oscillatoryAdjoint_integrand
    (r : ℝ) (φ : Y × X → ℝ) (a : Y × X → ℂ) (v : Y) (x y : X) :
    smoothPatchOscillatoryAmplitude r φ a (v,x) *
      conj (smoothPatchOscillatoryAmplitude r φ a (v,y)) =
    Complex.exp ((r : ℂ)*Complex.I*((φ (v,y)-φ (v,x) : ℝ) : ℂ)) *
      (a (v,x) * conj (a (v,y))) := by
  simp only [smoothPatchOscillatoryAmplitude, map_mul, ← Complex.exp_conj,
    Complex.conj_ofReal, Complex.conj_I, map_neg, Complex.ofReal_sub, Complex.ofReal_neg]
  rw [show (- (r : ℂ)) * -Complex.I * (φ (v,y) : ℂ) =
    (r : ℂ)*Complex.I*(φ (v,y) : ℂ) by ring]
  rw [show (r : ℂ)*Complex.I*((φ (v,y) : ℂ)-(φ (v,x) : ℂ)) =
    (-(r : ℂ))*Complex.I*(φ (v,x) : ℂ) + (r : ℂ)*Complex.I*(φ (v,y) : ℂ) by ring,
    Complex.exp_add]
  ring

theorem smoothPatch_oscillatoryAdjoint_identity
    (ν : Measure Y) (r : ℝ) (φ : Y × X → ℝ) (a : Y × X → ℂ) (x y : X) :
    smoothPatchAdjointKernel ν (smoothPatchOscillatoryAmplitude r φ a) (x,y) =
      ∫ v, Complex.exp ((r : ℂ)*Complex.I*((φ (v,y)-φ (v,x) : ℝ) : ℂ)) *
      (a (v,x) * conj (a (v,y))) ∂ν := by
  unfold smoothPatchAdjointKernel
  congr 1
  funext v
  exact smoothPatch_oscillatoryAdjoint_integrand r φ a v x y

end Falconer
