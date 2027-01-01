import Falconer.SchwartzMeasureSmoothing
import Falconer.CompactSchwartzAmplitude
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

open Set MeasureTheory
open scoped FourierTransform InnerProductSpace ENNReal ContDiff
namespace Falconer
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Schwartz inversion against any finite measure in finite-dimensional
Euclidean space, in the same convention as the physical smoothing. -/
theorem smoothPatch_measure_schwartz_test_general (μ : Measure E) [IsFiniteMeasure μ]
    (φ : SchwartzMap E ℂ) :
    (∫ x, φ x ∂μ) = ∫ r, (𝓕 φ) r * spatialMeasureFourier μ (-r) := by
  let ψ := SchwartzMap.fourierTransformCLM ℂ φ
  have hψ : (ψ : E → ℂ) = 𝓕 φ := rfl
  let F (r x : E) := ψ r * spatialFourierChar x (-r)
  have hnorm (r x : E) : ‖F r x‖ = ‖ψ r‖ := by
    simp [F,norm_mul,spatialFourierChar_norm]
  have hcont : Continuous (Function.uncurry F) := by
    unfold F spatialFourierChar
    fun_prop
  have hInt : Integrable (Function.uncurry F) (volume.prod μ) := by
    apply (integrable_prod_iff hcont.measurable.aestronglyMeasurable).2
    constructor
    · filter_upwards [] with r
      apply (integrable_const ‖ψ r‖).mono'
        (hcont.comp (continuous_const.prodMk continuous_id)).measurable.aestronglyMeasurable
      exact Filter.Eventually.of_forall (fun x => by simp [Function.uncurry,hnorm])
    · simp_rw [Function.uncurry,hnorm,integral_const]
      exact ψ.integrable.norm.const_mul _
  have hInv (x : E) : (∫ r, F r x) = φ x := by
    calc
      _ = Real.fourierIntegralInv ψ x := by
        rw [Real.fourierIntegralInv_eq']
        apply integral_congr_ae
        filter_upwards [] with r
        simp [F,spatialFourierChar,inner_neg_right,real_inner_comm,smul_eq_mul]
        rw [mul_comm (ψ r)]
      _ = φ x := by
        rw [hψ]
        exact φ.integrable.fourier_inversion (hψ ▸ ψ.integrable) φ.continuous.continuousAt
  calc
    _ = ∫ x, ∫ r, F r x ∂volume ∂μ := by simp_rw [hInv]
    _ = ∫ r, ∫ x, F r x ∂μ := (integral_integral_swap hInt).symm
    _ = _ := by
      simp_rw [F, integral_const_mul, spatialMeasureFourier, show ∀ r, ψ r = (𝓕 φ) r from fun r => congrFun hψ r]


/-- Exact smoothing test multiplier formula with an arbitrary signed Schwartz
kernel, integrated in physical difference coordinates. -/
theorem smoothPatch_shifted_test_multiplier
    (K φ : SchwartzMap E ℂ) (x : E) :
    (∫ z, K z * φ (x+z)) =
    ∫ r, (𝓕 φ) r * spatialFourierChar x (-r) * (𝓕 K) (-r) := by
  let ψ := SchwartzMap.fourierTransformCLM ℂ φ
  have hψ : (ψ : E → ℂ) = 𝓕 φ := rfl
  let F (r z : E) := ψ r * spatialFourierChar (x+z) (-r) * K z
  have hnorm (r z : E) : ‖F r z‖ = ‖ψ r‖ * ‖K z‖ := by
    simp [F,norm_mul,spatialFourierChar_norm]
  have hcont : Continuous (Function.uncurry F) := by
    unfold F spatialFourierChar
    fun_prop
  have hInt : Integrable (Function.uncurry F) (volume.prod volume) := by
    apply (integrable_prod_iff hcont.measurable.aestronglyMeasurable).2
    constructor
    · filter_upwards [] with r
      apply (K.integrable.norm.const_mul ‖ψ r‖).mono'
        (hcont.comp (continuous_const.prodMk continuous_id)).measurable.aestronglyMeasurable
      exact Filter.Eventually.of_forall (fun z => by simp [Function.uncurry,hnorm])
    · simp_rw [Function.uncurry,hnorm,integral_const_mul]
      exact ψ.integrable.norm.mul_const _
  have hInv (z : E) : (∫ r, ψ r * spatialFourierChar (x+z) (-r)) = φ (x+z) := by
    calc
      _ = Real.fourierIntegralInv ψ (x+z) := by
        rw [Real.fourierIntegralInv_eq']
        apply integral_congr_ae
        filter_upwards [] with r
        simp [spatialFourierChar,inner_neg_right,real_inner_comm,smul_eq_mul]
        rw [mul_comm (ψ r)]
      _ = φ (x+z) := by
        rw [hψ]
        exact φ.integrable.fourier_inversion (hψ ▸ ψ.integrable) φ.continuous.continuousAt
  have hchar (r z : E) : spatialFourierChar (x+z) (-r) =
      spatialFourierChar x (-r) * spatialFourierChar z (-r) := by
    rw [spatialFourierChar,spatialFourierChar,spatialFourierChar,← Complex.exp_add,inner_add_left]
    congr 1
    push_cast
    ring
  calc
    _ = ∫ z, ∫ r, F r z := by
      apply integral_congr_ae
      filter_upwards [] with z
      rw [mul_comm,← hInv z,← integral_mul_const]
    _ = ∫ r, ∫ z, F r z := (integral_integral_swap hInt).symm
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [] with r
      simp only [F,hchar]
      rw [show (fun z => ψ r * (spatialFourierChar x (-r) * spatialFourierChar z (-r)) * K z) =
        (fun z => (ψ r * spatialFourierChar x (-r)) * (spatialFourierChar z (-r) * K z)) from
          funext fun z => by ring, integral_const_mul]
      congr 1
      rw [Real.fourierIntegral_eq']
      apply integral_congr_ae
      filter_upwards [] with z
      simp [spatialFourierChar,smul_eq_mul,real_inner_comm]

/-- Integrating the shifted test over the original measure preserves the
same Fourier multiplier and the original measure Fourier factor. -/
theorem smoothPatch_measure_shifted_test_multiplier
    (μ : Measure E) [IsFiniteMeasure μ] (K φ : SchwartzMap E ℂ) :
    (∫ x, ∫ z, K z * φ (x+z) ∂volume ∂μ) =
    ∫ r, (𝓕 φ) r * (𝓕 K) (-r) * spatialMeasureFourier μ (-r) := by
  let ψ := SchwartzMap.fourierTransformCLM ℂ φ
  let θ := SchwartzMap.fourierTransformCLM ℂ K
  let F (r x : E) := ψ r * θ (-r) * spatialFourierChar x (-r)
  have hcont : Continuous (Function.uncurry F) := by
    unfold F spatialFourierChar
    fun_prop
  let B := SchwartzMap.seminorm ℝ 0 0 θ
  have hB (r : E) : ‖θ (-r)‖ ≤ B := by
    simpa [B] using SchwartzMap.norm_pow_mul_le_seminorm ℝ θ 0 (-r)
  have hbound (r x : E) : ‖F r x‖ ≤ ‖ψ r‖ * B := by
    simp only [F,norm_mul,spatialFourierChar_norm,mul_one]
    exact mul_le_mul_of_nonneg_left (hB r) (norm_nonneg _)
  have hInt : Integrable (Function.uncurry F) (volume.prod μ) := by
    apply (integrable_prod_iff hcont.measurable.aestronglyMeasurable).2
    constructor
    · filter_upwards [] with r
      apply (integrable_const (‖ψ r‖ * B)).mono'
        (hcont.comp (continuous_const.prodMk continuous_id)).measurable.aestronglyMeasurable
      exact Filter.Eventually.of_forall (hbound r)
    · have hn (r x : E) : ‖F r x‖ = ‖ψ r * θ (-r)‖ := by
        simp [F,norm_mul,spatialFourierChar_norm]
      simp_rw [Function.uncurry,hn,integral_const]
      have hp : Integrable (fun r => ‖ψ r * θ (-r)‖) := by
        apply (ψ.integrable.norm.mul_const B).mono'
          (ψ.continuous.mul (θ.continuous.comp continuous_neg)).norm.measurable.aestronglyMeasurable
        exact Filter.Eventually.of_forall (fun r => by
          rw [Real.norm_of_nonneg (norm_nonneg _),norm_mul]
          exact mul_le_mul_of_nonneg_left (hB r) (norm_nonneg _))
      exact hp.const_mul _
  calc
    _ = ∫ x, ∫ r, F r x ∂volume ∂μ := by
      apply integral_congr_ae
      filter_upwards [] with x
      rw [smoothPatch_shifted_test_multiplier]
      apply integral_congr_ae
      filter_upwards [] with r
      dsimp [F,ψ,θ]
      ring
    _ = ∫ r, ∫ x, F r x ∂μ := (integral_integral_swap hInt).symm
    _ = _ := by
      simp_rw [F,integral_const_mul,spatialMeasureFourier]
      rfl

/-- Physical convolution of the signed kernel with the original measure,
tested against a Schwartz function. The convolution is never treated as
a positive measure. -/
theorem smoothPatch_convolution_test_multiplier
    (μ : Measure E) [IsFiniteMeasure μ] (K φ : SchwartzMap E ℂ) :
    (∫ u, (∫ x, K (u-x) ∂μ) * φ u) =
    ∫ r, (𝓕 φ) r * (𝓕 K) (-r) * spatialMeasureFourier μ (-r) := by
  let F (x u : E) := K (u-x) * φ u
  let B := SchwartzMap.seminorm ℝ 0 0 φ
  have hB (u : E) : ‖φ u‖ ≤ B := by
    simpa [B] using SchwartzMap.norm_pow_mul_le_seminorm ℝ φ 0 u
  have hcont : Continuous (Function.uncurry F) := by
    unfold F
    fun_prop
  have hInt : Integrable (Function.uncurry F) (μ.prod volume) := by
    apply (integrable_prod_iff hcont.measurable.aestronglyMeasurable).2
    have hs (x : E) : Integrable (fun u => ‖K (u-x)‖ * B) :=
      (K.integrable.norm.comp_sub_right x).mul_const B
    have hrow (x : E) : Integrable (fun u => F x u) := by
      apply (hs x).mono'
        (hcont.comp (continuous_const.prodMk continuous_id)).measurable.aestronglyMeasurable
      exact Filter.Eventually.of_forall (fun u => by
        change ‖K (u-x) * φ u‖ ≤ ‖K (u-x)‖ * B
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left (hB u) (norm_nonneg _))
    constructor
    · exact Filter.Eventually.of_forall hrow
    · apply (integrable_const ((∫ u, ‖K u‖) * B)).mono'
      · exact (hcont.measurable.norm.stronglyMeasurable.integral_prod_right).aestronglyMeasurable
      · filter_upwards [] with x
        rw [Real.norm_of_nonneg (integral_nonneg (fun u => norm_nonneg _))]
        calc
          _ ≤ ∫ u, ‖K (u-x)‖ * B := integral_mono (hrow x).norm (hs x)
            (fun u => by
              simp only [Function.uncurry,F,norm_mul]
              exact mul_le_mul_of_nonneg_left (hB u) (norm_nonneg _))
          _ = _ := by rw [integral_mul_const, integral_sub_right_eq_self (fun u : E => ‖K u‖) x]
  calc
    _ = ∫ u, ∫ x, F x u ∂μ := by simp_rw [F,integral_mul_const]
    _ = ∫ x, ∫ u, F x u ∂volume ∂μ := (integral_integral_swap hInt).symm
    _ = ∫ x, ∫ z, K z * φ (x+z) ∂volume ∂μ := by
      apply integral_congr_ae
      filter_upwards [] with x
      rw [← integral_add_right_eq_self (F x) x]
      apply integral_congr_ae
      filter_upwards [] with z
      simp [F,add_comm z x]
    _ = _ := smoothPatch_measure_shifted_test_multiplier μ K φ

/-- The exact convolution smoothing error is supported in the frequency
tail, provided the Fourier multiplier equals one on the cutoff ball. -/
theorem smoothPatch_convolution_test_tail
    (μ : Measure E) [IsFiniteMeasure μ] (K φ : SchwartzMap E ℂ)
    (R : ℝ) (hplateau : ∀ r : E, ‖r‖ ≤ R → (𝓕 K) (-r) = 1) :
    (∫ x, φ x ∂μ) - (∫ u, (∫ x, K (u-x) ∂μ) * φ u) =
    ∫ r in {r : E | R < ‖r‖},
      (𝓕 φ) r * spatialMeasureFourier μ (-r) * (1 - (𝓕 K) (-r)) := by
  let ψ := SchwartzMap.fourierTransformCLM ℂ φ
  let θ := SchwartzMap.fourierTransformCLM ℂ K
  let M := μ.real univ
  let B := SchwartzMap.seminorm ℝ 0 0 θ
  have hB (r : E) : ‖θ (-r)‖ ≤ B := by
    simpa [B] using SchwartzMap.norm_pow_mul_le_seminorm ℝ θ 0 (-r)
  have hM : ∀ r : E, ‖spatialMeasureFourier μ (-r)‖ ≤ M :=
    fun r => spatialMeasureFourier_norm_le μ (-r)
  have hm := (spatialMeasureFourier_measurable μ).comp measurable_neg
  have hi : Integrable (fun r => ψ r * spatialMeasureFourier μ (-r)) := by
    apply (ψ.integrable.norm.mul_const M).mono'
      (ψ.continuous.measurable.mul hm).aestronglyMeasurable
    exact Filter.Eventually.of_forall (fun r => by
      rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hM r) (norm_nonneg _))
  have hj : Integrable (fun r => ψ r * θ (-r) * spatialMeasureFourier μ (-r)) := by
    apply ((ψ.integrable.norm.mul_const B).mul_const M).mono'
      (((ψ.continuous.mul (θ.continuous.comp continuous_neg)).measurable).mul hm).aestronglyMeasurable
    exact Filter.Eventually.of_forall (fun r => by
      simp only [norm_mul]
      exact mul_le_mul (mul_le_mul_of_nonneg_left (hB r) (norm_nonneg _)) (hM r)
        (norm_nonneg _) (by positivity))
  rw [smoothPatch_measure_schwartz_test_general,smoothPatch_convolution_test_multiplier]
  change (∫ r, ψ r * spatialMeasureFourier μ (-r)) -
    (∫ r, ψ r * θ (-r) * spatialMeasureFourier μ (-r)) = _
  rw [← integral_sub hi hj, ← integral_indicator (measurableSet_lt measurable_const continuous_norm.measurable)]
  apply integral_congr_ae
  filter_upwards [] with r
  by_cases hr : R < ‖r‖
  · simp [hr,Set.indicator_of_mem,show r ∈ {r : E | R < ‖r‖} from hr,ψ,θ]
    ring
  · have h := hplateau r (le_of_not_gt hr)
    simp [hr,ψ,θ,h,Set.indicator_of_not_mem]

/-- A uniform high-frequency tail majorant in the extended norm, without
a generalized transform API for signed smooth densities. -/
theorem smoothPatch_convolution_test_tail_bound
    (μ : Measure E) [IsFiniteMeasure μ] (K φ : SchwartzMap E ℂ)
    (R : ℝ) (hplateau : ∀ r : E, ‖r‖ ≤ R → (𝓕 K) (-r) = 1) :
    ‖(∫ x, φ x ∂μ) - (∫ u, (∫ x, K (u-x) ∂μ) * φ u)‖ₑ ≤
    ∫⁻ r in {r : E | R < ‖r‖},
      ENNReal.ofReal (‖(𝓕 φ) r‖ * μ.real univ * ‖1 - (𝓕 K) (-r)‖) := by
  rw [smoothPatch_convolution_test_tail μ K φ R hplateau]
  apply (enorm_integral_le_lintegral_enorm _).trans
  apply lintegral_mono
  intro r
  simp only [← ofReal_norm_eq_enorm, norm_mul]
  apply ENNReal.ofReal_le_ofReal
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (spatialMeasureFourier_norm_le μ (-r)) (norm_nonneg _))
    (norm_nonneg _)

/-- For each positive cutoff radius, an actual inverse-Schwartz Fourier
kernel exists with compactly supported multiplier, equal to one on the
entire required closed ball and norm at most one everywhere. -/
theorem smoothPatch_exists_compact_multiplier (R : ℝ) (hR : 0 < R) :
    ∃ K : SchwartzMap E ℂ,
      HasCompactSupport (𝓕 K) ∧
      (∀ r : E, ‖r‖ ≤ R → (𝓕 K) (-r) = 1) ∧
      (∀ r : E, ‖(𝓕 K) r‖ ≤ 1) := by
  let β : ContDiffBump (0:E) := ⟨R,2*R,hR,by linarith⟩
  let f : E → ℂ := fun x => (β x : ℂ)
  have hf : ContDiff ℝ ∞ f := Complex.ofRealCLM.contDiff.comp β.contDiff
  have hs : Function.support f = Function.support (⇑β) := by
    ext x
    simp [f,Function.mem_support]
  have hc : HasCompactSupport f := by
    unfold HasCompactSupport tsupport
    rw [hs]
    exact β.hasCompactSupport
  let θ := compactSchwartzAmplitude f hf hc
  let K := (SchwartzMap.fourierTransformCLE ℂ).symm θ
  have hθ : (𝓕 K) = f := by
    have h := (SchwartzMap.fourierTransformCLE ℂ).apply_symm_apply θ
    exact congrArg (fun a : SchwartzMap E ℂ => (a : E → ℂ)) h
  refine ⟨K,hθ.symm ▸ hc,?_,?_⟩
  · intro r hr
    rw [hθ]
    have hb : -r ∈ Metric.closedBall (0:E) β.rIn := by
      simpa [Metric.mem_closedBall,dist_zero_right,β] using hr
    simp [f,β.one_of_mem_closedBall hb]
  · intro r
    rw [hθ]
    simp [f,Complex.norm_real,abs_of_nonneg (β.nonneg)]
    exact β.le_one

/-- The physically rescaled Schwartz kernel has precisely the Fourier
multiplier with inversely scaled frequency. -/
theorem smoothPatch_scaled_kernel_fourier (K : SchwartzMap E ℂ)
    (R : ℝ) (hR : 0 < R) (r : E) :
    𝓕 (fun x : E => ((R^Module.finrank ℝ E : ℝ) : ℂ) * K (R • x)) r =
      (𝓕 K) (R⁻¹ • r) := by
  let d := Module.finrank ℝ E
  let F (x : E) := spatialFourierChar x (R⁻¹ • r) * K x
  have hF (x : E) : F (R • x) = spatialFourierChar x r * K (R • x) := by
    unfold F spatialFourierChar
    rw [real_inner_smul_left,real_inner_smul_right]
    have he : R * (R⁻¹ * ⟪x,r⟫_ℝ) = ⟪x,r⟫_ℝ := by
      rw [← mul_assoc,mul_inv_cancel₀ hR.ne',one_mul]
    rw [he]
  rw [Real.fourierIntegral_eq',Real.fourierIntegral_eq']
  simp only [smul_eq_mul]
  change (∫ x, spatialFourierChar x r * (((R^d : ℝ) : ℂ) * K (R • x))) = ∫ x, F x
  calc
    _ = ((R^d : ℝ) : ℂ) * ∫ x, F (R • x) := by
      rw [← integral_const_mul]
      apply integral_congr_ae
      filter_upwards [] with x
      rw [hF]
      ring
    _ = _ := by
      rw [Measure.integral_comp_smul_of_nonneg volume F R (hR := hR.le)]
      rw [Complex.real_smul,Complex.ofReal_inv,← mul_assoc,mul_inv_cancel₀]
      · simp
      · exact_mod_cast pow_ne_zero d hR.ne'

/-- The rescaled kernel itself remains a Schwartz map, without modifying
the physical integral or normalization. -/
theorem smoothPatch_exists_scaled_kernel (K : SchwartzMap E ℂ)
    (R : ℝ) (hR : 0 < R) :
    ∃ KR : SchwartzMap E ℂ,
      (∀ x : E, KR x = ((R^Module.finrank ℝ E : ℝ) : ℂ) * K (R • x)) ∧
      ∀ r : E, (𝓕 KR) r = (𝓕 K) (R⁻¹ • r) := by
  let L := LinearEquiv.smulOfNeZero ℝ E R hR.ne'
  let A : E ≃L[ℝ] E := ContinuousLinearEquiv.ofHomothety L R hR
    (fun x => by simp [L,LinearEquiv.smulOfNeZero_apply,norm_smul,Real.norm_eq_abs,abs_of_pos hR])
  let KR := ((R^Module.finrank ℝ E : ℝ) : ℂ) •
    SchwartzMap.compCLMOfContinuousLinearEquiv ℂ A K
  have hKR (x : E) : KR x = ((R^Module.finrank ℝ E : ℝ) : ℂ) * K (R • x) := by
    dsimp only [KR]
    rw [SchwartzMap.smul_apply]
    simp only [SchwartzMap.compCLMOfContinuousLinearEquiv_apply,Function.comp_apply,smul_eq_mul]
    change ((R^Module.finrank ℝ E : ℝ) : ℂ) * K (R • x) = _
    rfl
  refine ⟨KR,hKR,fun r => ?_⟩
  rw [show (KR : E → ℂ) = _ from funext hKR]
  exact smoothPatch_scaled_kernel_fourier K R hR r

/-- One fixed compact frequency plateau yields all positive dilations,
and the direct smoothing error is bounded by twice the original mass
times the high-frequency integral of the actual test transform. -/
theorem smoothPatch_fixed_kernel_scaled_tail
    (C : ℝ) (hC : 0 < C) :
    ∃ K : SchwartzMap E ℂ, HasCompactSupport (𝓕 K) ∧
      ∀ (R : ℝ), 0 < R → ∃ KR : SchwartzMap E ℂ,
        (∀ x : E, KR x = ((R^Module.finrank ℝ E : ℝ) : ℂ) * K (R • x)) ∧
        (∀ r : E, (𝓕 KR) r = (𝓕 K) (R⁻¹ • r)) ∧
        (∀ (μ : Measure E) [IsFiniteMeasure μ] (φ : SchwartzMap E ℂ),
          ‖(∫ x, φ x ∂μ) - (∫ u, (∫ x, KR (u-x) ∂μ) * φ u)‖ₑ ≤
          ∫⁻ r in {r : E | C*R < ‖r‖}, ENNReal.ofReal (‖(𝓕 φ) r‖ * μ.real univ * 2)) := by
  obtain ⟨K,hc,hp,hb⟩ := smoothPatch_exists_compact_multiplier (E := E) C hC
  refine ⟨K,hc,fun R hR => ?_⟩
  obtain ⟨KR,hKR,hFourier⟩ := smoothPatch_exists_scaled_kernel K R hR
  refine ⟨KR,hKR,hFourier,fun μ _ φ => ?_⟩
  have hplateau (r : E) (hr : ‖r‖ ≤ C*R) : (𝓕 KR) (-r) = 1 := by
    rw [hFourier,smul_neg]
    apply hp
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hR)]
    rw [mul_comm,← div_eq_mul_inv]
    exact (div_le_iff₀ hR).mpr hr
  apply (smoothPatch_convolution_test_tail_bound μ KR φ (C*R) hplateau).trans
  apply lintegral_mono
  intro r
  apply ENNReal.ofReal_le_ofReal
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  calc
    ‖1 - (𝓕 KR) (-r)‖ ≤ ‖(1:ℂ)‖ + ‖(𝓕 KR) (-r)‖ := norm_sub_le _ _
    _ ≤ 2 := by rw [hFourier,norm_one]; linarith [hb (R⁻¹ • -r)]

end
end Falconer
