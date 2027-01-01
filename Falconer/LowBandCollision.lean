import Falconer.LowCutoffMajorant
import Falconer.TranslatedBinCollision

open Set MeasureTheory
open scoped ENNReal SchwartzMap
namespace Falconer

/-- Low radial energy is bounded by one scale B times the unshifted
collision mass of precisely the same distance law. No change of model
mass or auxiliary exponent is required. -/
theorem lowDistanceEnergy_kernel_collision (χ : 𝓢(ℝ, ℂ))
    (hχ : ∀ r, (χ r).im = 0) (hχ₀ : ∀ r, 0 ≤ (χ r).re)
    (hχ₁ : ∀ r ∈ Icc (0:ℝ) 1, 1 ≤ (χ r).re) :
    ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ {X : Type*} [MeasurableSpace X]
      (μ : Measure X) [IsFiniteMeasure μ] (u : X → ℝ) (hu : Measurable u)
      (B : ℝ), 0 < B →
      ENNReal.ofReal (∫ r in (0:ℝ)..B,
        lowDistanceEnergy μ (fun x => 2*Real.pi*u x) r) ≤
      ENNReal.ofReal B * C * (μ.prod μ) {p : X × X | |u p.1-u p.2| ≤ B⁻¹} := by
  obtain ⟨C,hC,h⟩ := lowDistanceEnergy_low_band_kernel χ hχ hχ₀ hχ₁
  let S := ENNReal.ofReal (∑' j : ℤ, TranslatedBinCollision.offsetWeight j)
  refine ⟨ENNReal.ofReal C * S, ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top, ?_⟩
  intro X inst μ instfin u hu B hB
  let K : X × X → ℝ := fun p => B*C*(1+B*|u p.1-u p.2|)^(-2:ℝ)
  have hg : Integrable K (μ.prod μ) := by
    apply (integrable_const (B*C)).mono'
    · exact (measurable_const.mul ((measurable_const.add (measurable_const.mul
        (continuous_abs.measurable.comp ((hu.comp measurable_fst).sub (hu.comp measurable_snd))))).pow_const _)).aestronglyMeasurable
    · filter_upwards [] with p
      dsimp [K]
      rw [abs_of_nonneg (by positivity)]
      apply mul_le_of_le_one_right (by positivity)
      apply Real.rpow_le_one_of_one_le_of_nonpos
      · have : 0 ≤ B*|u p.1-u p.2| := by positivity
        linarith
      · norm_num
  have hn : 0 ≤ᵐ[μ.prod μ] K := Filter.Eventually.of_forall fun p => by dsimp [K]; positivity
  refine (ENNReal.ofReal_le_ofReal (h μ u hu B hB)).trans ?_
  change ENNReal.ofReal (∫ p, K p ∂μ.prod μ) ≤ _
  rw [ofReal_integral_eq_lintegral_ofReal hg hn]
  have hK (p : X × X) : ENNReal.ofReal (K p) =
      ENNReal.ofReal (B*C) * ENNReal.ofReal
      (TranslatedBinCollision.collisionKernel B⁻¹ (Prod.map u u p)) := by
    rw [← ENNReal.ofReal_mul (by positivity)]
    congr 1
    unfold K TranslatedBinCollision.collisionKernel
    dsimp
    rw [Real.rpow_neg (by positivity), Real.rpow_two, div_inv_eq_mul, mul_comm (|u p.1-u p.2|) B, one_div]
  simp_rw [hK]
  rw [lintegral_const_mul _ (by unfold TranslatedBinCollision.collisionKernel; fun_prop)]
  have hbin := TranslatedBinCollision.kernel_pushforward_bound (inv_pos.mpr hB) μ μ u u hu hu
  have hSet : Prod.map u u ⁻¹' TranslatedBinCollision.collision B⁻¹ 1 0 =
      {p : X × X | |u p.1-u p.2| ≤ B⁻¹} := by
    ext p
    simp [TranslatedBinCollision.collision]
  rw [hSet, ← ENNReal.rpow_add_of_nonneg (1/2:ℝ) (1/2:ℝ) (by norm_num) (by norm_num)] at hbin
  norm_num at hbin
  rw [ENNReal.ofReal_mul hB.le]
  simpa [S, mul_assoc] using mul_le_mul_left' hbin (ENNReal.ofReal B * ENNReal.ofReal C)

end Falconer
