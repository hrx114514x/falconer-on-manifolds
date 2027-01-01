import Falconer.SmoothPatchBandNorm
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

open Set MeasureTheory
open scoped FourierTransform InnerProductSpace ENNReal
namespace Falconer
noncomputable section
set_option maxHeartbeats 2000000

/-- A finite-measure band is reproduced by convolution with a wider
Schwartz plateau. This is ordinary L¹ Fourier inversion, not a
distribution-valued convolution. -/
theorem patchBand_reproduce (μ : Measure ℝ) [IsFiniteMeasure μ]
    (K H : SchwartzMap ℝ ℂ)
    (hp : ∀ r, (𝓕 H) r * (𝓕 K) r = (𝓕 K) r)
    (x : ℝ) :
    (∫ y, H (x-y) * patchBandDensity μ K y) = patchBandDensity μ K x := by
  let u := patchBandDensity μ K
  let ψ := SchwartzMap.fourierTransformCLM ℂ H
  let F (r y : ℝ) := ψ r * spatialFourierChar (x-y) (-r) * u y
  have hu : Integrable u := patchBand_density_integrable μ K
  have hum : Measurable u := by
    have hc : Continuous (fun p : ℝ × ℝ => K (p.1-p.2)) :=
      K.continuous.comp (continuous_fst.sub continuous_snd)
    exact hc.measurable.stronglyMeasurable.integral_prod_right'.measurable
  have hchar : Continuous (fun p : ℝ × ℝ => spatialFourierChar (x-p.2) (-p.1)) := by
    unfold spatialFourierChar
    fun_prop
  have hF : AEStronglyMeasurable (Function.uncurry F) (volume.prod volume) :=
    ((ψ.continuous.comp continuous_fst).aestronglyMeasurable.mul hchar.aestronglyMeasurable).mul
      (hum.comp measurable_snd).aestronglyMeasurable
  have hn (r y : ℝ) : ‖F r y‖ = ‖ψ r‖ * ‖u y‖ := by simp [F,norm_mul,spatialFourierChar_norm]
  have hI : Integrable (Function.uncurry F) (volume.prod volume) := by
    apply (integrable_prod_iff hF).2
    constructor
    · filter_upwards [] with r
      apply (hu.norm.const_mul ‖ψ r‖).mono'
      · exact (((ψ.continuous.comp (continuous_const : Continuous fun _ : ℝ => r)).aestronglyMeasurable).mul
          ((hchar.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)).mul hu.aestronglyMeasurable
      · exact Filter.Eventually.of_forall (fun y => by simp [Function.uncurry,hn])
    · simp_rw [Function.uncurry,hn,integral_const_mul]
      exact ψ.integrable.norm.mul_const _
  have hi (y : ℝ) : (∫ r, ψ r * spatialFourierChar (x-y) (-r)) = H (x-y) := by
    calc
      _ = 𝓕⁻ ψ (x-y) := by
        rw [Real.fourierIntegralInv_eq']
        apply integral_congr_ae
        filter_upwards [] with r
        simp [spatialFourierChar,inner_neg_right,real_inner_comm,smul_eq_mul,mul_comm]

      _ = H (x-y) := H.integrable.fourier_inversion ψ.integrable H.continuous.continuousAt
  have hrow (r : ℝ) : (∫ y, F r y) =
      spatialFourierChar x (-r) * ((𝓕 K) r * spatialMeasureFourier μ r) := by
    have he (y : ℝ) : F r y = (ψ r * spatialFourierChar x (-r)) *
        (spatialFourierChar y r * u y) := by
      simp only [F,patchBand_char_sub,neg_neg]
      ring
    simp_rw [he,integral_const_mul]
    have hU : (∫ y, spatialFourierChar y r * u y) = 𝓕 u r := by
      rw [Real.fourierIntegral_eq']
      rfl
    rw [hU,patchBand_density_fourier]
    change (ψ r * spatialFourierChar x (-r)) *
      ((𝓕 K) r * spatialMeasureFourier μ r) = _
    calc
      _ = spatialFourierChar x (-r) *
        (((𝓕 H) r * (𝓕 K) r) * spatialMeasureFourier μ r) := by
          change _ = spatialFourierChar x (-r) * ((ψ r * (𝓕 K) r) * spatialMeasureFourier μ r)
          ring
      _ = _ := by rw [hp]
  calc
    _ = ∫ y, ∫ r, F r y := by
      apply integral_congr_ae
      filter_upwards [] with y
      rw [← hi y,← integral_mul_const]
    _ = ∫ r, ∫ y, F r y := (integral_integral_swap hI).symm
    _ = _ := by
      rw [patchBand_density_inverse μ K x,Real.fourierIntegralInv_eq']
      apply integral_congr_ae
      filter_upwards [] with r
      rw [hrow]
      simp [spatialFourierChar,inner_neg_right,real_inner_comm,smul_eq_mul,mul_comm]

/-- True L¹ translation bound for a Schwartz kernel, with no
pointwise bound by its global derivative required. -/
theorem patchBand_kernel_translate_nonneg (H : SchwartzMap ℝ ℂ) (h : ℝ) (hh : 0 ≤ h) :
    (∫ x, ‖H (x+h)-H x‖) ≤ h * ∫ x, ‖deriv H x‖ := by
  let D := SchwartzMap.derivCLM ℂ H
  have hD : Integrable (fun x => deriv H x) := D.integrable
  have hDc : Continuous (fun x => deriv H x) := D.continuous
  let F (t x : ℝ) := ‖deriv H (x+t)‖
  have hc : Continuous (Function.uncurry F) := by
    exact hDc.norm.comp (continuous_snd.add continuous_fst)
  let ν := (volume : Measure ℝ).restrict (Ioc 0 h)
  letI : IsFiniteMeasure ν := ⟨by simp [ν]⟩
  have hF : Integrable (Function.uncurry F) (ν.prod volume) := by
    apply (integrable_prod_iff hc.measurable.aestronglyMeasurable).2
    constructor
    · exact Filter.Eventually.of_forall (fun t => hD.norm.comp_add_right t)
    · simp only [Function.uncurry,F,norm_norm]
      change Integrable (fun t => ∫ x, ‖deriv H (x+t)‖) ν
      simp_rw [integral_add_right_eq_self (fun x : ℝ => ‖deriv H x‖)]
      exact integrable_const _
  have hpoint (x : ℝ) : ‖H (x+h)-H x‖ ≤ ∫ t, F t x ∂ν := by
    have hd (t : ℝ) : HasDerivAt (fun t => H (x+t)) (deriv H (x+t)) t := by
      have hdH : HasDerivAt (fun y : ℝ => H y) (deriv H (x+t)) (x+t) :=
        H.differentiableAt.hasDerivAt
      have hdT : HasDerivAt (fun y : ℝ => x+y) 1 t := by
        simpa using ((hasDerivAt_id t).const_add x)
      simpa using hdH.scomp t hdT
    have hi : IntervalIntegrable (fun t => deriv H (x+t)) volume 0 h :=
      (hDc.comp (continuous_const.add continuous_id)).intervalIntegrable _ _
    have he : H (x+h)-H x = ∫ t in (0:ℝ)..h, deriv H (x+t) := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t) hi, add_zero]
    rw [he,intervalIntegral.integral_of_le hh]
    exact norm_integral_le_integral_norm _
  have hInt : Integrable (fun x => ‖H (x+h)-H x‖) :=
    ((H.integrable.comp_add_right h).sub H.integrable).norm
  calc
    _ ≤ ∫ x, ∫ t, F t x ∂ν := integral_mono hInt hF.integral_prod_right hpoint
    _ = ∫ t, ∫ x, F t x ∂volume ∂ν := (integral_integral_swap hF).symm
    _ = _ := by
      simp_rw [F,integral_add_right_eq_self (fun x : ℝ => ‖deriv H x‖),integral_const]
      simp [ν,measureReal_def,Real.volume_Ioc,hh,smul_eq_mul]

theorem patchBand_kernel_translate (H : SchwartzMap ℝ ℂ) (h : ℝ) :
    (∫ x, ‖H (x+h)-H x‖) ≤ |h| * ∫ x, ‖deriv H x‖ := by
  by_cases hh : 0 ≤ h
  · rw [abs_of_nonneg hh]
    exact patchBand_kernel_translate_nonneg H h hh
  · rw [abs_of_nonpos (le_of_not_ge hh)]
    calc
      _ = ∫ x, ‖H (x+(-h))-H x‖ := by
        rw [← integral_add_right_eq_self (fun x : ℝ => ‖H (x+h)-H x‖) (-h)]
        apply integral_congr_ae
        filter_upwards [] with x
        simp [norm_sub_rev,add_assoc]
      _ ≤ _ := patchBand_kernel_translate_nonneg H (-h) (by linarith)

/-- Actual translation of the reproduced band is estimated by the convolution
of the cutoff translation difference with the original band, not by the
original measure's total mass. -/
theorem patchBand_reproduced_translate (μ : Measure ℝ) [IsFiniteMeasure μ]
    (K H : SchwartzMap ℝ ℂ)
    (hp : ∀ r, (𝓕 H) r * (𝓕 K) r = (𝓕 K) r) (h : ℝ) :
    (∫ x, ‖patchBandDensity μ K (x+h)-patchBandDensity μ K x‖) ≤
      (∫ x, ‖H (x+h)-H x‖) * (∫ x, ‖patchBandDensity μ K x‖) := by
  let u := patchBandDensity μ K
  let G (z : ℝ) := H (z+h)-H z
  let F (y x : ℝ) := ‖G (x-y)‖ * ‖u y‖
  have hu : Integrable u := patchBand_density_integrable μ K
  have hum : Measurable u := by
    have hc : Continuous (fun p : ℝ × ℝ => K (p.1-p.2)) :=
      K.continuous.comp (continuous_fst.sub continuous_snd)
    exact hc.measurable.stronglyMeasurable.integral_prod_right'.measurable
  have hg : Integrable G := (H.integrable.comp_add_right h).sub H.integrable
  have hgC : Continuous G := (H.continuous.comp (continuous_id.add continuous_const)).sub H.continuous
  have hc : Continuous (fun p : ℝ × ℝ => ‖G (p.2-p.1)‖) := hgC.norm.comp (continuous_snd.sub continuous_fst)
  have hF : AEStronglyMeasurable (Function.uncurry F) (volume.prod volume) :=
    hc.aestronglyMeasurable.mul (hum.norm.comp measurable_fst).aestronglyMeasurable
  have hI : Integrable (Function.uncurry F) (volume.prod volume) := by
    apply (integrable_prod_iff hF).2
    constructor
    · exact Filter.Eventually.of_forall (fun y => (hg.norm.comp_sub_right y).mul_const ‖u y‖)
    · simp only [Function.uncurry,F,Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
      simp_rw [integral_mul_const,integral_sub_right_eq_self (fun x : ℝ => ‖G x‖)]
      exact hu.norm.const_mul _
  let B := SchwartzMap.seminorm ℝ 0 0 H
  have hrow (x : ℝ) : Integrable (fun y => H (x-y) * u y) := by
    apply (hu.norm.const_mul B).mono'
      ((H.continuous.comp (continuous_const.sub continuous_id)).aestronglyMeasurable.mul hu.aestronglyMeasurable)
    exact Filter.Eventually.of_forall (fun y => by
      change ‖H (x-y) * u y‖ ≤ B * ‖u y‖
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (by
        simpa [B] using SchwartzMap.norm_pow_mul_le_seminorm ℝ H 0 (x-y)) (norm_nonneg _))
  have hpoint (x : ℝ) : ‖u (x+h)-u x‖ ≤ ∫ y, F y x := by
    change ‖patchBandDensity μ K (x+h)-patchBandDensity μ K x‖ ≤ _
    rw [← patchBand_reproduce μ K H hp (x+h),← patchBand_reproduce μ K H hp x]
    rw [← integral_sub (hrow (x+h)) (hrow x)]
    apply (norm_integral_le_integral_norm _).trans_eq
    apply integral_congr_ae
    filter_upwards [] with y
    change ‖H (x+h-y)*u y-H (x-y)*u y‖ = ‖G (x-y)‖ * ‖u y‖
    rw [← sub_mul,norm_mul]
    simp [G,show x+h-y = x-y+h by ring]
  have hi : Integrable (fun x => ‖u (x+h)-u x‖) := ((hu.comp_add_right h).sub hu).norm
  calc
    _ ≤ ∫ x, ∫ y, F y x := integral_mono hi hI.integral_prod_right hpoint
    _ = ∫ y, ∫ x, F y x := (integral_integral_swap hI).symm
    _ = _ := by
      simp_rw [F,integral_mul_const,integral_sub_right_eq_self (fun x : ℝ => ‖G x‖),integral_const_mul]
      rfl

theorem patchBand_reproduced_derivative_bound (μ : Measure ℝ) [IsFiniteMeasure μ]
    (K H : SchwartzMap ℝ ℂ)
    (hp : ∀ r, (𝓕 H) r * (𝓕 K) r = (𝓕 K) r) (h : ℝ) :
    (∫ x, ‖patchBandDensity μ K (x+h)-patchBandDensity μ K x‖) ≤
      (|h| * ∫ x, ‖deriv H x‖) * ∫ x, ‖patchBandDensity μ K x‖ :=
  (patchBand_reproduced_translate μ K H hp h).trans <|
    mul_le_mul_of_nonneg_right (patchBand_kernel_translate H h)
      (integral_nonneg fun _ => norm_nonneg _)

/-- The scaling of the physical L¹ kernel translation modulus costs exactly
one power of R. -/
theorem patchBand_scaled_translate (H HR : SchwartzMap ℝ ℂ) (R : ℝ) (hR : 0 < R)
    (he : ∀ x, HR x = (R:ℂ) * H (R*x)) (h : ℝ) :
    (∫ x, ‖HR (x+h)-HR x‖) ≤ (|h| * R) * ∫ x, ‖deriv H x‖ := by
  simp_rw [he,← mul_sub,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hR, mul_add,integral_const_mul]
  let F (x : ℝ) := ‖H (x+R*h)-H x‖
  have hs := Measure.integral_comp_smul_of_nonneg (volume : Measure ℝ) F R (hR := hR.le)
  simp only [Module.finrank_self,pow_one,smul_eq_mul] at hs
  change R * (∫ x : ℝ, F (R * x)) ≤ _
  rw [hs,← mul_assoc,mul_inv_cancel₀ hR.ne',one_mul]
  have hc := patchBand_kernel_translate H (R*h)
  simpa [F,abs_mul,abs_of_pos hR,mul_comm R |h|] using hc

theorem patchBand_scaled_reproduced_translate (μ : Measure ℝ) [IsFiniteMeasure μ]
    (K H HR : SchwartzMap ℝ ℂ) (R : ℝ) (hR : 0 < R)
    (he : ∀ x, HR x = (R:ℂ) * H (R*x))
    (hp : ∀ r, (𝓕 HR) r * (𝓕 K) r = (𝓕 K) r) (h : ℝ) :
    (∫ x, ‖patchBandDensity μ K (x+h)-patchBandDensity μ K x‖) ≤
      ((|h| * R) * ∫ x, ‖deriv H x‖) * ∫ x, ‖patchBandDensity μ K x‖ :=
  (patchBand_reproduced_translate μ K HR hp h).trans <|
    mul_le_mul_of_nonneg_right (patchBand_scaled_translate H HR R hR he h)
      (integral_nonneg fun _ => norm_nonneg _)

/-- Uniform Bernstein translation constant for all actual Schwartz bands
whose multipliers vanish outside the ball of radius C*R. The single
wider Schwartz plateau is chosen before R and the band itself. -/
theorem patchBand_bernstein_uniform (C : ℝ) (hC : 0 < C) :
    ∃ B ≥ (0 : ℝ), ∀ (R : ℝ), 0 < R →
      ∀ (μ : Measure ℝ) [IsFiniteMeasure μ] (K : SchwartzMap ℝ ℂ),
      (∀ r, C*R < |r| → (𝓕 K) r = 0) → ∀ h : ℝ,
      (∫ x, ‖patchBandDensity μ K (x+h)-patchBandDensity μ K x‖) ≤
        (|h| * R * B) * ∫ x, ‖patchBandDensity μ K x‖ := by
  obtain ⟨H,_,hplateau,_⟩ := smoothPatch_exists_compact_multiplier (E := ℝ) C hC
  refine ⟨∫ x, ‖deriv H x‖,integral_nonneg (fun _ => norm_nonneg _),?_⟩
  intro R hR μ _ K hK h
  obtain ⟨HR,hHR,hF⟩ := smoothPatch_exists_scaled_kernel H R hR
  have hHR' (x : ℝ) : HR x = (R:ℂ)*H (R*x) := by
    simpa [Module.finrank_self,pow_one,smul_eq_mul] using hHR x
  have hp (r : ℝ) : (𝓕 HR) r * (𝓕 K) r = (𝓕 K) r := by
    by_cases hr : C*R < |r|
    · rw [hK r hr,mul_zero]
    · have hle : ‖-(R⁻¹ • r)‖ ≤ C := by
        rw [norm_neg,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hR),mul_comm,← div_eq_mul_inv]
        exact (div_le_iff₀ hR).mpr (le_of_not_gt hr)
      have he := hplateau _ hle
      rw [neg_neg] at he
      rw [hF,he,one_mul]
  exact patchBand_scaled_reproduced_translate μ K H HR R hR hHR' hp h

end
end Falconer
