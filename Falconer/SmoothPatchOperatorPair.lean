import Falconer.SeparatedAngularL2
import Falconer.SmoothPatchAdjointRadial
import Falconer.SmoothPatchShellBudget

/-! Pairing the actual smoothed input and output densities uses a single
Cauchy--Schwarz in the transverse spatial variable. This is a squared
energy estimate, not a pointwise oscillatory estimate. -/
open Set MeasureTheory
open scoped ENNReal
namespace Falconer
variable {Y T : Type*} [MeasurableSpace Y] [MeasurableSpace T]

theorem smoothPatch_pair_pointwise (ν : Measure Y) (F g : Y → ℂ)
    (hF : Measurable F) (hg : Measurable g) :
    ‖∫ v, F v * g v ∂ν‖ₑ ^ 2 ≤
      (∫⁻ v, ‖F v‖ₑ ^ 2 ∂ν) * (∫⁻ v, ‖g v‖ₑ ^ 2 ∂ν) := by
  have h := common_angle_sq_le_independent ν (fun _ => 1) F (fun v => star (g v))
    hF (Complex.continuous_conj.measurable.comp hg) 1 (by simp) (by simp)
  have hs (z : ℂ) : ‖star z‖ₑ = ‖z‖ₑ := by rw [← ofReal_norm_eq_enorm, norm_star, ofReal_norm_eq_enorm]
  simpa only [one_mul, one_pow, star_star, hs] using h

theorem smoothPatch_pair_energy (ν : Measure Y) [SFinite ν]
    (ρ : Measure T) [SFinite ρ] (F : Y × T → ℂ) (g : Y → ℂ)
    (hF : Measurable F) (hg : Measurable g)
    (hgtop : (∫⁻ v, ‖g v‖ₑ ^ 2 ∂ν) ≠ ⊤) :
    (∫⁻ t, ‖∫ v, F (v,t) * g v ∂ν‖ₑ ^ 2 ∂ρ) ≤
      (∫⁻ v, ‖g v‖ₑ ^ 2 ∂ν) * ∫⁻ p, ‖F p‖ₑ ^ 2 ∂(ν.prod ρ) := by
  let G := ∫⁻ v, ‖g v‖ₑ ^ 2 ∂ν
  calc
    _ ≤ ∫⁻ t, G * (∫⁻ v, ‖F (v,t)‖ₑ ^ 2 ∂ν) ∂ρ := by
      apply lintegral_mono
      intro t
      change ‖∫ v, F (v,t) * g v ∂ν‖ₑ ^ 2 ≤ G * ∫⁻ v, ‖F (v,t)‖ₑ ^ 2 ∂ν
      rw [mul_comm]
      exact smoothPatch_pair_pointwise ν _ _ (hF.comp (measurable_id.prodMk measurable_const)) hg
    _ = _ := by
      rw [lintegral_const_mul' _ _ hgtop]
      congr 1
      exact (lintegral_prod_symm _ (hF.enorm.pow_const _).aemeasurable).symm

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem smoothPatch_pair_adjoint_radial
    (μ : Measure E) [μ.IsAddHaarMeasure] (ν : Measure Y) [IsFiniteMeasure ν]
    (ρ : Measure T) [IsFiniteMeasure ρ]
    (S : Set E) (hS : μ S < ⊤)
    (A : (Y × T) × E → ℂ) (hA : Measurable A) (f : E → ℂ) (hf : Measurable f)
    (g : Y → ℂ) (hg : Measurable g)
    (M B : ℝ) (hM : 0 ≤ M) (hB : 0 ≤ B)
    (hAb : ∀ q, ‖A q‖ ≤ M) (hfb : ∀ u, ‖f u‖ ≤ B)
    (hAzero : ∀ v u, u ∉ S → A (v,u) = 0)
    (R m C : ℝ) (hR : 0 < R) (hm : (Module.finrank ℝ E:ℝ) < m) (hC : 0 ≤ C)
    (hK : ∀ x ∈ S, ∀ y ∈ S,
      ‖smoothPatchAdjointKernel (ν.prod ρ) A (x,y)‖ ≤ C*(1+R*dist x y)^(-m))
    (Bf Bg : ℝ≥0∞)
    (hft : (∫⁻ u, ‖f u‖ₑ ^ 2 ∂μ.restrict S) ≤ Bf)
    (hgt : (∫⁻ v, ‖g v‖ₑ ^ 2 ∂ν) ≤ Bg) (hBg : Bg ≠ ⊤) :
    (∫⁻ t, ‖∫ v, smoothPatchOperator (μ.restrict S) A f (v,t) * g v ∂ν‖ₑ ^ 2 ∂ρ) ≤
      Bg * (ENNReal.ofReal (C*(μ (Metric.ball 0 1)).toReal*(2:ℝ)^(Module.finrank ℝ E:ℝ) /
        (1-(2:ℝ)^((Module.finrank ℝ E:ℝ)-m))*R^(-(Module.finrank ℝ E:ℝ))) * Bf) := by
  letI : IsFiniteMeasure (μ.restrict S) := ⟨by rwa [Measure.restrict_apply MeasurableSet.univ, univ_inter]⟩
  let K := ENNReal.ofReal (C*(μ (Metric.ball 0 1)).toReal*(2:ℝ)^(Module.finrank ℝ E:ℝ) /
    (1-(2:ℝ)^((Module.finrank ℝ E:ℝ)-m))*R^(-(Module.finrank ℝ E:ℝ)))
  let F := smoothPatchOperator (μ.restrict S) A f
  have hF : Measurable F := smoothPatch_operator_measurable _ _ hA _ hf
  have h := smoothPatch_adjoint_radial_restrict μ (ν.prod ρ) S hS A hA f hf M B hM hB hAb hfb
    hAzero R m C hR hm hC hK
  have hconv (z : ℂ) : ENNReal.ofReal (‖z‖^2) = ‖z‖ₑ ^ 2 := by
    rw [ENNReal.ofReal_pow (norm_nonneg _) 2, ofReal_norm_eq_enorm]
  simp only [hconv] at h
  exact (smoothPatch_pair_energy ν ρ F g hF hg (ne_top_of_le_ne_top hBg hgt)).trans
    (mul_le_mul' hgt (h.trans (mul_le_mul_left' hft K)))
/-- Translate the product of the two smoothing bounds and the adjoint
kernel loss into the normalized shell integral. -/
theorem smoothPatch_normalized_shell_from_pair
    (g : ℝ → ℂ) (R k s A B C : ℝ) (hR : 0 < R)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hg : ContinuousOn g (Icc ((1:ℝ)/2) 2))
    (h : (∫⁻ t in Ioc ((1:ℝ)/2) 2, ‖g t‖ₑ ^ 2) ≤
      ENNReal.ofReal (C*R^(k-s)) *
        (ENNReal.ofReal (A*R^(-k)) * ENNReal.ofReal (B*R^(k-s)))) :
    (∫ t in ((1:ℝ)/2)..2, ‖g t‖^2) ≤ (A*B*C)*R^(k-2*s) := by
  have hi : IntervalIntegrable (fun t => ‖g t‖^2) volume ((1:ℝ)/2) 2 :=
    (hg.norm.pow 2).intervalIntegrable_of_Icc (by norm_num)
  have hconv (z : ℂ) : ENNReal.ofReal (‖z‖^2) = ‖z‖ₑ ^ 2 := by
    rw [ENNReal.ofReal_pow (norm_nonneg _) 2, ofReal_norm_eq_enorm]
  have heq : ENNReal.ofReal (∫ t in ((1:ℝ)/2)..2, ‖g t‖^2) =
      ∫⁻ t in Ioc ((1:ℝ)/2) 2, ‖g t‖ₑ ^ 2 := by
    rw [intervalIntegral.integral_of_le (by norm_num), ofReal_integral_eq_lintegral_ofReal hi.1
      (Filter.Eventually.of_forall fun _ => sq_nonneg _)]
    simp_rw [hconv]
  have hval : C*R^(k-s) * (A*R^(-k) * (B*R^(k-s))) =
      (A*B*C)*R^(k-2*s) := by
    rw [← smoothPatch_operator_exponent R k s A B C hR]
    ring
  rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ A*R^(-k)),
    ← ENNReal.ofReal_mul (by positivity : 0 ≤ C*R^(k-s)), hval, ← heq] at h
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity : 0 ≤ (A*B*C)*R^(k-2*s))).mp h
end Falconer
