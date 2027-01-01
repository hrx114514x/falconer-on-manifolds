import Falconer.SmoothPatchOperatorPair
import Falconer.SmoothPatchL2Endpoint
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Apply the squared shell estimate to the pushforward of the actual
finite original measure. This endpoint explicitly retains the still
needed approximant energy and uniform comparison conditions. -/
open Set MeasureTheory Filter
open scoped ENNReal InnerProductSpace
namespace Falconer
set_option maxHeartbeats 400000
variable {X : Type*} [MeasurableSpace X]

theorem smoothPatch_distanceLaw_fourier (μ : Measure X) (D : X → ℝ)
    (hD : Measurable D) (r : ℝ) :
    spatialMeasureFourier (μ.map D) r =
      ∫ x, Complex.exp (↑(-2 * Real.pi * D x * r) * Complex.I) ∂μ := by
  unfold spatialMeasureFourier
  rw [integral_map (f := fun x : ℝ => spatialFourierChar x r) hD.aemeasurable
    ((continuous_spatialFourierChar.comp (continuous_id.prodMk continuous_const)).measurable.aestronglyMeasurable)]
  apply integral_congr_ae
  filter_upwards [] with x
  simp only [spatialFourierChar, RCLike.inner_apply, conj_trivial]
  congr 2
  ring

theorem smoothPatch_realMeasureFourier_continuous
    (μ : Measure ℝ) [IsFiniteMeasure μ] :
    Continuous (spatialMeasureFourier μ) := by
  have hchar : Continuous (fun p : ℝ × ℝ => spatialFourierChar p.1 p.2) := by
    unfold spatialFourierChar
    fun_prop
  unfold spatialMeasureFourier
  apply continuous_of_dominated (μ := μ) (F := fun r x : ℝ => spatialFourierChar x r) (bound := fun _ : ℝ => (1:ℝ))
  · intro r
    exact (hchar.comp (show Continuous (fun x : ℝ => (x,r)) from continuous_id.prodMk continuous_const)).measurable.aestronglyMeasurable
  · intro r
    exact Eventually.of_forall fun x => by rw [spatialFourierChar_norm]
  · exact integrable_const _
  · filter_upwards [] with x
    change Continuous (fun r : ℝ => spatialFourierChar x r)
    unfold spatialFourierChar
    fun_prop

theorem smoothPatch_shell_of_approximation
    (μ : Measure ℝ) [IsFiniteMeasure μ]
    (g : ℝ → ℝ → ℂ) (k s ℓ A B : ℝ)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hℓ : -2*ℓ ≤ k-2*s)
    (hg : ∀ R ≥ 1, ContinuousOn (g R) (Icc ((1:ℝ)/2) 2))
    (happrox : ∀ R ≥ 1, (∫ τ in ((1:ℝ)/2)..2, ‖g R τ‖^2) ≤ A*R^(k-2*s))
    (herr : ∀ R ≥ 1, ∀ τ ∈ Icc ((1:ℝ)/2) 2,
      ‖spatialMeasureFourier μ (R*τ)-g R τ‖ ≤ B*R^(-ℓ)) :
    ∀ R ≥ 1, (∫⁻ r in Icc (R/2) (2*R), ‖spatialMeasureFourier μ r‖ₑ ^ 2) ≤
      ENNReal.ofReal ((2*A+3*B^2)*R^(k+1-2*s)) := by
  intro R hR
  have hab : R/2 ≤ 2*R := by linarith
  have hf := smoothPatch_realMeasureFourier_continuous μ
  have hh := smoothPatch_radial_shell_budget (spatialMeasureFourier μ) (g R) R k s ℓ A B hR
    hA hB hℓ hf.continuousOn (hg R hR) (happrox R hR) (herr R hR)
  have hi : IntervalIntegrable (fun r => ‖spatialMeasureFourier μ r‖^2) volume (R/2) (2*R) :=
    (hf.norm.pow 2).intervalIntegrable _ _
  rw [intervalIntegral.integral_of_le hab] at hh
  have hconv (z : ℂ) : ENNReal.ofReal (‖z‖^2) = ‖z‖ₑ ^ 2 := by
    rw [ENNReal.ofReal_pow (norm_nonneg _) 2, ofReal_norm_eq_enorm]
  have heq : ENNReal.ofReal (∫ r in Ioc (R/2) (2*R), ‖spatialMeasureFourier μ r‖^2) =
      ∫⁻ r in Ioc (R/2) (2*R), ‖spatialMeasureFourier μ r‖ₑ ^ 2 := by
    rw [ofReal_integral_eq_lintegral_ofReal hi.1
      (Eventually.of_forall fun _ => sq_nonneg _)]
    simp_rw [hconv]
  rw [Measure.restrict_congr_set (Ioc_ae_eq_Icc (μ := (volume : Measure ℝ))).symm, ← heq]
  exact ENNReal.ofReal_le_ofReal hh

theorem smoothPatch_density_of_approximation
    (μ : Measure ℝ) [IsFiniteMeasure μ]
    (g : ℝ → ℝ → ℂ) (k : ℕ) (s ℓ A B : ℝ)
    (hk : 2 ≤ k) (hs : (k : ℝ)*2-1 < 2*s)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hℓ : -2*ℓ ≤ (k:ℝ)-2*s)
    (hg : ∀ R ≥ 1, ContinuousOn (g R) (Icc ((1:ℝ)/2) 2))
    (happrox : ∀ R ≥ 1, (∫ τ in ((1:ℝ)/2)..2, ‖g R τ‖^2) ≤ A*R^((k:ℝ)-2*s))
    (herr : ∀ R ≥ 1, ∀ τ ∈ Icc ((1:ℝ)/2) 2,
      ‖spatialMeasureFourier μ (R*τ)-g R τ‖ ≤ B*R^(-ℓ)) :
    μ ≪ volume ∧ volume.withDensity (μ.rnDeriv volume) = μ := by
  apply smoothPatch_measure_density_of_annular_energy μ (2*A+3*B^2) k s hk hs (by positivity)
  intro n
  exact smoothPatch_shell_of_approximation μ g k s ℓ A B hA hB hℓ hg happrox herr
    (2^n) (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2))

/-- A normalized approximant proved by Tonelli/Schur directly in
Lebesgue energy also suffices at the same strict dimensional threshold. -/
theorem smoothPatch_density_of_lintegral_approximation
    (μ : Measure ℝ) [IsFiniteMeasure μ]
    (g : ℝ → ℝ → ℂ) (k : ℕ) (s ℓ A B : ℝ)
    (hk : 2 ≤ k) (hs : (k : ℝ)*2-1 < 2*s)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hℓ : -2*ℓ ≤ (k:ℝ)-2*s)
    (hg : ∀ R ≥ 1, ContinuousOn (g R) (Icc ((1:ℝ)/2) 2))
    (happrox : ∀ R ≥ 1, (∫⁻ τ in Ioc ((1:ℝ)/2) 2, ‖g R τ‖ₑ^2) ≤
      ENNReal.ofReal (A*R^((k:ℝ)-2*s)))
    (herr : ∀ R ≥ 1, ∀ τ ∈ Icc ((1:ℝ)/2) 2,
      ‖spatialMeasureFourier μ (R*τ)-g R τ‖ ≤ B*R^(-ℓ)) :
    μ ≪ volume ∧ volume.withDensity (μ.rnDeriv volume) = μ := by
  apply smoothPatch_density_of_approximation μ g k s ℓ A B hk hs hA hB hℓ hg _ herr
  intro R hR
  have h := happrox R hR
  have hconv (z : ℂ) : ENNReal.ofReal (‖z‖^2) = ‖z‖ₑ^2 := by
    rw [ENNReal.ofReal_pow (norm_nonneg _) 2,ofReal_norm_eq_enorm]
  have hi : IntervalIntegrable (fun τ => ‖g R τ‖^2) volume ((1:ℝ)/2) 2 :=
    ((hg R hR).norm.pow 2).intervalIntegrable_of_Icc (by norm_num)
  have heq : ENNReal.ofReal (∫ τ in ((1:ℝ)/2)..2, ‖g R τ‖^2) =
      ∫⁻ τ in Ioc ((1:ℝ)/2) 2, ‖g R τ‖ₑ^2 := by
    rw [intervalIntegral.integral_of_le (by norm_num), ofReal_integral_eq_lintegral_ofReal hi.1
      (Eventually.of_forall fun _ => sq_nonneg _)]
    simp_rw [hconv]
  rw [← heq] at h
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity : 0 ≤ A*R^((k:ℝ)-2*s))).mp h

end Falconer
