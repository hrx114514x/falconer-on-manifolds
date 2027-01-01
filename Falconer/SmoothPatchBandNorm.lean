import Falconer.SmoothPatchCutoffComparison
import Mathlib.MeasureTheory.Function.L2Space

open Set MeasureTheory
open scoped FourierTransform InnerProductSpace ENNReal ComplexConjugate
namespace Falconer
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Unlike the original measure, the Schwartz convolution has a genuine
Lebesgue-integrable density, regardless of atoms in that measure. -/
def patchBandDensity (μ : Measure E) (K : SchwartzMap E ℂ) (x : E) :=
  ∫ a, K (x-a) ∂μ

theorem patchBand_char_add (a b r : E) :
    spatialFourierChar (a+b) r = spatialFourierChar a r * spatialFourierChar b r := by
  rw [spatialFourierChar,spatialFourierChar,spatialFourierChar,← Complex.exp_add,inner_add_left]
  congr 1
  push_cast
  ring

theorem patchBand_char_sub (a b r : E) :
    spatialFourierChar (a-b) r = spatialFourierChar a r * spatialFourierChar b (-r) := by
  rw [spatialFourierChar,spatialFourierChar,spatialFourierChar,← Complex.exp_add,inner_sub_left,
    inner_neg_right]
  congr 1
  push_cast
  ring

theorem patchBand_density_integrable (μ : Measure E) [IsFiniteMeasure μ]
    (K : SchwartzMap E ℂ) : Integrable (patchBandDensity μ K) volume := by
  let F (a x : E) := K (x-a)
  have hc : Continuous (Function.uncurry F) := by unfold F; fun_prop
  have hI : Integrable (Function.uncurry F) (μ.prod volume) := by
    apply (integrable_prod_iff hc.measurable.aestronglyMeasurable).2
    constructor
    · exact Filter.Eventually.of_forall (fun a => K.integrable.comp_sub_right a)
    · change Integrable (fun a => ∫ x, ‖K (x-a)‖) μ
      simp_rw [integral_sub_right_eq_self (fun x : E => ‖K x‖)]
      exact integrable_const _
  exact hI.integral_prod_right

/-- Direct L¹ Fourier transform of the physical convolution, via Fubini and
translation invariance. No L² extension of Fourier is used. -/
theorem patchBand_density_fourier (μ : Measure E) [IsFiniteMeasure μ]
    (K : SchwartzMap E ℂ) (r : E) :
    𝓕 (patchBandDensity μ K) r = (𝓕 K) r * spatialMeasureFourier μ r := by
  let F (a x : E) := spatialFourierChar x r * K (x-a)
  have hc : Continuous (Function.uncurry F) := by unfold F spatialFourierChar; fun_prop
  have hNorm (a x : E) : ‖F a x‖ = ‖K (x-a)‖ := by simp [F,norm_mul,spatialFourierChar_norm]
  have hI : Integrable (Function.uncurry F) (μ.prod volume) := by
    apply (integrable_prod_iff hc.measurable.aestronglyMeasurable).2
    constructor
    · filter_upwards [] with a
      apply (K.integrable.norm.comp_sub_right a).mono'
        (hc.comp (continuous_const.prodMk continuous_id)).measurable.aestronglyMeasurable
      exact Filter.Eventually.of_forall (fun x => by simp [Function.uncurry,hNorm])
    · simp_rw [Function.uncurry,hNorm,integral_sub_right_eq_self (fun x : E => ‖K x‖)]
      exact integrable_const _
  have hrow (a : E) : (∫ x, F a x) = (𝓕 K) r * spatialFourierChar a r := by
    rw [← integral_add_right_eq_self (F a) a]
    have hF (x : E) : F a (x+a) = spatialFourierChar x r * K x * spatialFourierChar a r := by
      simp only [F]
      rw [patchBand_char_add,add_sub_cancel_right]
      ring
    simp_rw [hF,integral_mul_const]
    rw [Real.fourierIntegral_eq']
    rfl
  calc
    _ = ∫ x, ∫ a, F a x ∂μ := by
      rw [Real.fourierIntegral_eq']
      simp_rw [F,patchBandDensity,integral_const_mul,smul_eq_mul]
      rfl
    _ = ∫ a, ∫ x, F a x ∂volume ∂μ := (integral_integral_swap hI).symm
    _ = _ := by simp_rw [hrow,integral_const_mul,spatialMeasureFourier]

theorem patchBand_multiplier_integrable (μ : Measure E) [IsFiniteMeasure μ]
    (K : SchwartzMap E ℂ) :
    Integrable (fun r => (𝓕 K) r * spatialMeasureFourier μ r) volume := by
  let ψ := SchwartzMap.fourierTransformCLM ℂ K
  let M := μ.real univ
  change Integrable (fun r => ψ r * spatialMeasureFourier μ r) volume
  apply (ψ.integrable.norm.mul_const M).mono'
    (ψ.continuous.measurable.mul (spatialMeasureFourier_measurable μ)).aestronglyMeasurable
  exact Filter.Eventually.of_forall (fun r => by
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (spatialMeasureFourier_norm_le μ r) (norm_nonneg _))

/-- Pointwise inverse Fourier formula for the physical convolution. The
Schwartz inversion theorem is applied to K alone before Fubini. -/
theorem patchBand_density_inverse (μ : Measure E) [IsFiniteMeasure μ]
    (K : SchwartzMap E ℂ) (x : E) :
    patchBandDensity μ K x =
      𝓕⁻ (fun r => (𝓕 K) r * spatialMeasureFourier μ r) x := by
  let ψ := SchwartzMap.fourierTransformCLM ℂ K
  let F (r a : E) := ψ r * spatialFourierChar (x-a) (-r)
  have hc : Continuous (Function.uncurry F) := by unfold F spatialFourierChar; fun_prop
  have hn (r a : E) : ‖F r a‖ = ‖ψ r‖ := by simp [F,norm_mul,spatialFourierChar_norm]
  have hI : Integrable (Function.uncurry F) (volume.prod μ) := by
    apply (integrable_prod_iff hc.measurable.aestronglyMeasurable).2
    constructor
    · filter_upwards [] with r
      apply (integrable_const ‖ψ r‖).mono'
        (hc.comp (continuous_const.prodMk continuous_id)).measurable.aestronglyMeasurable
      exact Filter.Eventually.of_forall (fun a => by simp [Function.uncurry,hn])
    · simp_rw [Function.uncurry,hn,integral_const]
      exact ψ.integrable.norm.const_mul _
  have hInv (a : E) : (∫ r, F r a) = K (x-a) := by
    calc
      _ = 𝓕⁻ ψ (x-a) := by
        rw [Real.fourierIntegralInv_eq']
        apply integral_congr_ae
        filter_upwards [] with r
        simp [F,spatialFourierChar,inner_neg_right,real_inner_comm,smul_eq_mul]
        rw [mul_comm (ψ r)]
      _ = K (x-a) := K.integrable.fourier_inversion ψ.integrable K.continuous.continuousAt
  calc
    _ = ∫ a, ∫ r, F r a ∂volume ∂μ := by simp_rw [patchBandDensity,hInv]
    _ = ∫ r, ∫ a, F r a ∂μ := (integral_integral_swap hI).symm
    _ = _ := by
      rw [Real.fourierIntegralInv_eq']
      apply integral_congr_ae
      filter_upwards [] with r
      have he (a : E) : F r a =
          (spatialFourierChar x (-r) * ψ r) * spatialFourierChar a r := by
        simp only [F]
        rw [patchBand_char_sub,neg_neg]
        ring
      simp_rw [he,integral_const_mul]
      simp [spatialMeasureFourier,spatialFourierChar,inner_neg_right,real_inner_comm,smul_eq_mul,ψ]
      ring

/-- Exact squared norm of a genuine Schwartz band of a finite positive
measure, including atomic measures. Both transforms here are ordinary
integrable Fourier integrals; no L² Plancherel extension is assumed. -/
theorem patchBand_density_norm_sq (μ : Measure E) [IsFiniteMeasure μ]
    (K : SchwartzMap E ℂ) :
    (∫ x, ‖patchBandDensity μ K x‖^2) =
      ∫ r, ‖(𝓕 K) r‖^2 * ‖spatialMeasureFourier μ r‖^2 := by
  let g := patchBandDensity μ K
  let b (r : E) := (𝓕 K) r * spatialMeasureFourier μ r
  have hg : Integrable g := patchBand_density_integrable μ K
  have hb : Integrable b := patchBand_multiplier_integrable μ K
  have hF : 𝓕 g = b := funext (patchBand_density_fourier μ K)
  have hI : ∀ x, 𝓕⁻ b x = g x := fun x => (patchBand_density_inverse μ K x).symm
  have hc : ∀ x : E, 𝓕 (fun r => conj (b r)) x = conj (𝓕⁻ b x) := by
    intro x
    rw [Real.fourierIntegral_eq',Real.fourierIntegralInv_eq',←integral_conj]
    apply integral_congr_ae
    filter_upwards [] with r
    simp only [smul_eq_mul,map_mul,← Complex.exp_conj,Complex.conj_ofReal,Complex.conj_I]
    congr 2
    push_cast
    ring
  have hflip := VectorFourier.integral_fourierIntegral_smul_eq_flip
    (L := innerₗ E) (μ := (volume : Measure E)) (ν := (volume : Measure E))
    Real.continuous_fourierChar (continuous_fst.inner continuous_snd) hg
    (Complex.conjCLE.toContinuousLinearMap.integrable_comp hb)
  have hfl : (innerₗ E : E →ₗ[ℝ] E →ₗ[ℝ] ℝ).flip = innerₗ E := by
    apply LinearMap.ext
    intro a
    apply LinearMap.ext
    intro c
    change ⟪c,a⟫_ℝ = ⟪a,c⟫_ℝ
    exact real_inner_comm a c
  have he : (∫ r, b r * conj (b r)) = ∫ x, g x * conj (g x) := by
    rw [hfl] at hflip
    simp only [smul_eq_mul, Complex.conjCLE_apply] at hflip
    change (∫ r, (𝓕 g) r * conj (b r)) = ∫ x, g x * 𝓕 (fun r => conj (b r)) x at hflip
    simpa only [hc,hF,hI] using hflip
  simp_rw [Complex.mul_conj,Complex.normSq_eq_norm_sq] at he
  have he' : ((∫ r, ‖b r‖^2 : ℝ) : ℂ) = ((∫ x, ‖g x‖^2 : ℝ) : ℂ) := by
    simpa only [← Complex.ofReal_pow, integral_complex_ofReal] using he
  have h := (Complex.ofReal_injective he').symm
  simpa only [g,b,norm_mul,mul_pow] using h

/-- Any bounded integrable function has integrable squared norm, without
using a Fourier or density theorem. -/
theorem patchBand_integrable_sq_of_bound {f : E → ℂ} (hf : Integrable f volume)
    (B : ℝ) (hB : ∀ x, ‖f x‖ ≤ B) :
    Integrable (fun x => ‖f x‖^2) volume := by
  apply (hf.norm.mul_const B).mono' (hf.aestronglyMeasurable.norm.pow 2)
  exact Filter.Eventually.of_forall (fun x => by
    change ‖‖f x‖^2‖ ≤ ‖f x‖ * B
    rw [Real.norm_of_nonneg (sq_nonneg _),pow_two]
    exact mul_le_mul_of_nonneg_left (hB x) (norm_nonneg _))

theorem patchBand_density_sq_integrable (μ : Measure E) [IsFiniteMeasure μ]
    (K : SchwartzMap E ℂ) : Integrable (fun x => ‖patchBandDensity μ K x‖^2) volume := by
  let B := SchwartzMap.seminorm ℝ 0 0 K
  apply patchBand_integrable_sq_of_bound (patchBand_density_integrable μ K) (B * μ.real univ)
  intro x
  unfold patchBandDensity
  apply norm_integral_le_of_norm_le_const
  exact Filter.Eventually.of_forall (fun a => by
    simpa [B] using SchwartzMap.norm_pow_mul_le_seminorm ℝ K 0 (x-a))

theorem patchBand_multiplier_sq_integrable (μ : Measure E) [IsFiniteMeasure μ]
    (K : SchwartzMap E ℂ) :
    Integrable (fun r => ‖(𝓕 K) r‖^2 * ‖spatialMeasureFourier μ r‖^2) volume := by
  let ψ := SchwartzMap.fourierTransformCLM ℂ K
  let B := SchwartzMap.seminorm ℝ 0 0 ψ
  have h := patchBand_integrable_sq_of_bound (patchBand_multiplier_integrable μ K)
    (B * μ.real univ) (fun r => by
      rw [norm_mul]
      exact mul_le_mul (by simpa [B,ψ] using SchwartzMap.norm_pow_mul_le_seminorm ℝ ψ 0 r)
        (spatialMeasureFourier_norm_le μ r) (norm_nonneg _) (by positivity))
  simpa only [norm_mul,mul_pow] using h

theorem patchBand_density_memLp (μ : Measure E) [IsFiniteMeasure μ]
    (K : SchwartzMap E ℂ) : MemLp (patchBandDensity μ K) 2 volume :=
  (memLp_two_iff_integrable_sq_norm (patchBand_density_integrable μ K).aestronglyMeasurable).2
    (patchBand_density_sq_integrable μ K)

/-- A genuinely compactly supported band multiplier bounded by B pays only
the energy on the same band. The original measure may have atoms. -/
theorem patchBand_density_sq_le_shell (μ : Measure E) [IsFiniteMeasure μ]
    (K : SchwartzMap E ℂ) (S : Set E) (hS : MeasurableSet S)
    (B : ℝ) (hB : 0 ≤ B) (hKB : ∀ r, ‖(𝓕 K) r‖ ≤ B)
    (hKS : ∀ r ∉ S, (𝓕 K) r = 0)
    (hi : IntegrableOn (fun r => ‖spatialMeasureFourier μ r‖^2) S volume) :
    (∫ x, ‖patchBandDensity μ K x‖^2) ≤
      B^2 * ∫ r in S, ‖spatialMeasureFourier μ r‖^2 := by
  rw [patchBand_density_norm_sq μ K,← integral_const_mul, ← integral_indicator hS]
  apply integral_mono (patchBand_multiplier_sq_integrable μ K)
    (IntegrableOn.integrable_indicator (hi.const_mul (B^2)) hS)
  intro r
  by_cases hr : r ∈ S
  · rw [Set.indicator_of_mem hr]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hKB r) _) (sq_nonneg _)
  · rw [Set.indicator_of_not_mem hr]
    dsimp only
    rw [hKS r hr]
    simp

theorem patchBand_shell_energy_integrable (μ : Measure E) [IsFiniteMeasure μ]
    (S : Set E) (hS : (volume : Measure E) S < ⊤) :
    IntegrableOn (fun r => ‖spatialMeasureFourier μ r‖^2) S volume := by
  letI : IsFiniteMeasure ((volume : Measure E).restrict S) := ⟨by simpa using hS⟩
  apply (integrable_const ((μ.real univ)^2)).mono'
    ((spatialMeasureFourier_measurable μ).norm.pow_const 2).aestronglyMeasurable
  exact Filter.Eventually.of_forall (fun r => by
    change ‖‖spatialMeasureFourier μ r‖^2‖ ≤ (μ.real univ)^2
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) (spatialMeasureFourier_norm_le μ r) _)

/-- Atomic smoke test: the kernel of a point mass is exactly its translate. -/
theorem patchBand_density_dirac (a : E) (K : SchwartzMap E ℂ) (x : E) :
    patchBandDensity (Measure.dirac a) K x = K (x-a) := by
  unfold patchBandDensity
  exact integral_dirac (fun y => K (x-y)) a

theorem patchBand_dirac_norm_sq (a : E) (K : SchwartzMap E ℂ) :
    (∫ x, ‖patchBandDensity (Measure.dirac a) K x‖^2) = ∫ r, ‖(𝓕 K) r‖^2 := by
  rw [patchBand_density_norm_sq]
  apply integral_congr_ae
  filter_upwards [] with r
  have h : spatialMeasureFourier (Measure.dirac a) r = spatialFourierChar a r := by
    unfold spatialMeasureFourier
    exact integral_dirac _ a
  simp [h,spatialFourierChar_norm]

end
end Falconer
