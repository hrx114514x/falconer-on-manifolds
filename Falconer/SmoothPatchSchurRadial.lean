import Falconer.SmoothPatchEnergy
import Falconer.SmoothPatchSchur
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-! A polynomially decaying adjoint kernel with exponent larger than
the input dimension has row and column masses of order R⁻ᵏ, and the
positive Schur pairing therefore has precisely that bound. -/
open Set MeasureTheory Metric
open scoped ENNReal
namespace Falconer
set_option linter.unusedSectionVars false
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem smoothPatch_decay_le_clipped (R m : ℝ) (hR : 0 < R) (hm : 0 ≤ m)
    (x y : E) :
    ENNReal.ofReal ((1+R*dist x y)^(-m)) ≤ smoothPatchKernel R⁻¹ m x y := by
  have hbase : 0 < 1+R*dist x y := by positivity
  rw [smoothPatchKernel]
  split_ifs with hd
  · rw [← ENNReal.ofReal_one]
    apply ENNReal.ofReal_le_ofReal
    rw [Real.rpow_neg hbase.le]
    apply inv_le_one_of_one_le₀
    exact Real.one_le_rpow (by linarith [mul_nonneg hR.le (dist_nonneg (x := x) (y := y))]) hm
  · have hdp : 0 < dist x y := lt_trans (inv_pos.mpr hR) (lt_of_not_ge hd)
    apply ENNReal.ofReal_le_ofReal
    rw [Real.rpow_neg hbase.le, ← Real.inv_rpow hbase.le]
    apply Real.rpow_le_rpow (inv_nonneg.mpr hbase.le) _ hm
    have hd' : R*dist x y ≤ 1+R*dist x y := by linarith
    have h := inv_anti₀ (mul_pos hR hdp) hd'
    simpa [mul_inv_rev,div_eq_mul_inv,mul_comm] using h

theorem smoothPatch_haar_kernel_row (μ : Measure E) [μ.IsAddHaarMeasure]
    (R m C : ℝ) (hR : 0 < R) (hm : (Module.finrank ℝ E:ℝ) < m) (hC : 0 ≤ C)
    (K : E × E → ℝ≥0∞)
    (hK : ∀ x y, K (x,y) ≤ ENNReal.ofReal (C*(1+R*dist x y)^(-m))) (x : E) :
    ∫⁻ y, K (x,y) ∂μ ≤ ENNReal.ofReal
      (C*(μ (ball 0 1)).toReal*(2:ℝ)^(Module.finrank ℝ E:ℝ) /
        (1-(2:ℝ)^((Module.finrank ℝ E:ℝ)-m))*R^(-(Module.finrank ℝ E:ℝ))) := by
  let d : ℝ := Module.finrank ℝ E
  let B := (μ (ball 0 1)).toReal
  have hB : 0 ≤ B := ENNReal.toReal_nonneg
  have hd : 0 ≤ d := by dsimp [d]; positivity
  have hF : ∀ z : E, ∀ a : ℝ, 0 < a → μ (closedBall z a) ≤ ENNReal.ofReal (B*a^d) := by
    intro z a ha
    rw [Measure.addHaar_closedBall μ z ha.le]
    dsimp [B,d]
    rw [Real.rpow_natCast,ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_toReal,
      mul_comm]
    exact measure_ball_lt_top.ne
  have hmeas : Measurable (smoothPatchKernel R⁻¹ m x) :=
    (measurable_const : Measurable (fun _ : E => (1:ℝ≥0∞))).ite
      (measurableSet_le (continuous_const.dist continuous_id).measurable measurable_const)
      (ENNReal.continuous_ofReal.measurable.comp
        ((measurable_const.div (continuous_const.dist continuous_id).measurable).pow_const _))
  calc
    _ ≤ ∫⁻ y, ENNReal.ofReal C * smoothPatchKernel R⁻¹ m x y ∂μ := by
      apply lintegral_mono
      intro y
      refine (hK x y).trans ?_
      rw [ENNReal.ofReal_mul hC]
      exact mul_le_mul_left' (smoothPatch_decay_le_clipped R m hR (hd.trans hm.le) x y) _
    _ = ENNReal.ofReal C * ∫⁻ y, smoothPatchKernel R⁻¹ m x y ∂μ :=
      lintegral_const_mul _ hmeas
    _ ≤ _ := by
      refine (mul_le_mul_left' (smoothPatchKernel_integral μ R⁻¹ m d B
        (inv_pos.mpr hR) hd hm hB hF x) _).trans_eq ?_
      rw [← ENNReal.ofReal_mul hC,Real.inv_rpow hR.le,← Real.rpow_neg hR.le]
      congr 1
      dsimp [d,B]
      ring

theorem smoothPatch_haar_schur (μ : Measure E) [μ.IsAddHaarMeasure]
    (R m C : ℝ) (hR : 0 < R) (hm : (Module.finrank ℝ E:ℝ) < m) (hC : 0 ≤ C)
    (K : E × E → ℝ≥0∞) (hKm : Measurable K)
    (hK : ∀ x y, K (x,y) ≤ ENNReal.ofReal (C*(1+R*dist x y)^(-m)))
    (f : E → ℝ) (hf : Measurable f) :
    ∫⁻ p, K p * ENNReal.ofReal (|f p.1| * |f p.2|) ∂(μ.prod μ) ≤
      ENNReal.ofReal (C*(μ (ball 0 1)).toReal*(2:ℝ)^(Module.finrank ℝ E:ℝ) /
        (1-(2:ℝ)^((Module.finrank ℝ E:ℝ)-m))*R^(-(Module.finrank ℝ E:ℝ))) *
      ∫⁻ x, ENNReal.ofReal ((f x)^2) ∂μ := by
  apply smoothPatch_schur_positive μ K hKm f hf _ (smoothPatch_haar_kernel_row μ R m C hR hm hC K hK)
  intro y
  exact smoothPatch_haar_kernel_row μ R m C hR hm hC (fun p => K (p.2,p.1))
    (fun x y => by rw [dist_comm]; exact hK y x) y

end Falconer
