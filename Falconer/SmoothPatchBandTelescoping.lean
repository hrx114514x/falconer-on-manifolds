import Falconer.SmoothPatchBandNorm
import Falconer.Dyadic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

/-! Fixed compact dyadic frequency plateau and exact band telescoping. -/
open Set MeasureTheory Filter
open scoped FourierTransform ENNReal InnerProductSpace ContDiff BigOperators Topology
namespace Falconer
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

def patchBandBump : ContDiffBump (0:E) := ⟨1,2,by norm_num,by norm_num⟩

def patchBandSymbol (x : E) : ℂ := ((patchBandBump (E := E)) x : ℂ)

theorem patchBandSymbol_plateau (x : E) (hx : ‖x‖ ≤ 1) :
    patchBandSymbol x = 1 := by
  have h : x ∈ Metric.closedBall (0:E) (patchBandBump (E := E)).rIn := by
    simpa [Metric.mem_closedBall,dist_zero_right,patchBandBump] using hx
  simp [patchBandSymbol,(patchBandBump (E := E)).one_of_mem_closedBall h]

theorem patchBandSymbol_zero (x : E) (hx : 2 ≤ ‖x‖) : patchBandSymbol x = 0 := by
  have h : (patchBandBump (E := E)).rOut ≤ dist x (0:E) := by
    simpa [dist_zero_right,patchBandBump] using hx
  simp [patchBandSymbol,(patchBandBump (E := E)).zero_of_le_dist h]

theorem patchBandSymbol_even (x : E) : patchBandSymbol (-x) = patchBandSymbol x := by
  simp [patchBandSymbol,(patchBandBump (E := E)).neg]

theorem patchBandSymbol_smooth : ContDiff ℝ ∞ (patchBandSymbol : E → ℂ) :=
  Complex.ofRealCLM.contDiff.comp (patchBandBump (E := E)).contDiff

theorem patchBandSymbol_compact : HasCompactSupport (patchBandSymbol : E → ℂ) := by
  have h : Function.support (patchBandSymbol : E → ℂ) = Function.support (⇑(patchBandBump (E := E))) := by
    ext x
    simp [patchBandSymbol,Function.mem_support]
  unfold HasCompactSupport tsupport
  rw [h]
  exact (patchBandBump (E := E)).hasCompactSupport

def patchBandTheta : SchwartzMap E ℂ :=
  compactSchwartzAmplitude patchBandSymbol patchBandSymbol_smooth patchBandSymbol_compact

def patchBandBase : SchwartzMap E ℂ := (SchwartzMap.fourierTransformCLE ℂ).symm patchBandTheta

theorem patchBandBase_fourier : 𝓕 (patchBandBase : SchwartzMap E ℂ) = patchBandSymbol := by
  have h := (SchwartzMap.fourierTransformCLE ℂ).apply_symm_apply (patchBandTheta : SchwartzMap E ℂ)
  exact congrArg (fun a : SchwartzMap E ℂ => (a : E → ℂ)) h

/-- Physically dilated fixed base kernel. -/
def patchBandLow (n : ℕ) : SchwartzMap E ℂ :=
  Classical.choose (smoothPatch_exists_scaled_kernel (patchBandBase : SchwartzMap E ℂ)
    ((2:ℝ)^n) (by positivity))

theorem patchBandLow_apply (n : ℕ) (x : E) :
    patchBandLow n x = ((((2:ℝ)^n)^Module.finrank ℝ E : ℝ) : ℂ) *
      patchBandBase (((2:ℝ)^n) • x) :=
  (Classical.choose_spec (smoothPatch_exists_scaled_kernel (patchBandBase : SchwartzMap E ℂ)
    ((2:ℝ)^n) (by positivity))).1 x

theorem patchBandLow_fourier (n : ℕ) (r : E) :
    𝓕 (patchBandLow n : SchwartzMap E ℂ) r = patchBandSymbol (((2:ℝ)^n)⁻¹ • r) := by
  rw [show 𝓕 (patchBandLow n : SchwartzMap E ℂ) r =
      𝓕 (patchBandBase : SchwartzMap E ℂ) (((2:ℝ)^n)⁻¹ • r) from
        (Classical.choose_spec (smoothPatch_exists_scaled_kernel
          (patchBandBase : SchwartzMap E ℂ) ((2:ℝ)^n) (by positivity))).2 r]
  rw [patchBandBase_fourier]

/-- Band zero is the low block. Higher bands are successive differences. -/
def patchBandPiece (n : ℕ) : SchwartzMap E ℂ :=
  match n with
  | 0 => patchBandLow 0
  | n+1 => patchBandLow (n+1) - patchBandLow n

theorem patchBandPiece_fourier_succ (n : ℕ) (r : E) :
    𝓕 (patchBandPiece (n+1) : SchwartzMap E ℂ) r =
      patchBandSymbol (((2:ℝ)^(n+1))⁻¹ • r) -
        patchBandSymbol (((2:ℝ)^n)⁻¹ • r) := by
  change (SchwartzMap.fourierTransformCLM ℂ (patchBandLow (n+1) - patchBandLow n)) r = _
  simp only [map_sub,SchwartzMap.sub_apply,SchwartzMap.fourierTransformCLM_apply,
    patchBandLow_fourier]

theorem patchBandLow_fourier_one (n : ℕ) (r : E) (hr : ‖r‖ ≤ (2:ℝ)^n) :
    𝓕 (patchBandLow n : SchwartzMap E ℂ) r = 1 := by
  rw [patchBandLow_fourier]
  apply patchBandSymbol_plateau
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity : 0 ≤ ((2:ℝ)^n)⁻¹),
    inv_mul_eq_div]
  exact (div_le_one (by positivity)).2 hr

theorem patchBandLow_fourier_zero (n : ℕ) (r : E) (hr : (2:ℝ)^(n+1) ≤ ‖r‖) :
    𝓕 (patchBandLow n : SchwartzMap E ℂ) r = 0 := by
  rw [patchBandLow_fourier]
  apply patchBandSymbol_zero
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity : 0 ≤ ((2:ℝ)^n)⁻¹),
    inv_mul_eq_div,le_div_iff₀ (by positivity)]
  simpa [pow_succ,mul_comm] using hr

theorem patchBandPiece_fourier_support (n : ℕ) :
    Function.support (𝓕 (patchBandPiece (n+1) : SchwartzMap E ℂ)) ⊆
      {r : E | (2:ℝ)^n < ‖r‖ ∧ ‖r‖ < 2^(n+2)} := by
  intro r hr
  have hne : (𝓕 (patchBandPiece (n+1) : SchwartzMap E ℂ)) r ≠ 0 := hr
  have he : (𝓕 (patchBandPiece (n+1) : SchwartzMap E ℂ)) r =
      𝓕 (patchBandLow (n+1) : SchwartzMap E ℂ) r -
      𝓕 (patchBandLow n : SchwartzMap E ℂ) r := by
    rw [patchBandPiece_fourier_succ,patchBandLow_fourier,patchBandLow_fourier]
  refine ⟨?_,?_⟩
  · by_contra! h
    have h' : ‖r‖ ≤ (2:ℝ)^(n+1) := by
      rw [pow_succ]; linarith [show 0 ≤ (2:ℝ)^n by positivity]
    exact hne (by rw [he,patchBandLow_fourier_one _ _ h',patchBandLow_fourier_one _ _ h,sub_self])
  · by_contra! h
    have h' : (2:ℝ)^(n+1) ≤ ‖r‖ := by
      rw [show n+2 = (n+1)+1 by omega,pow_succ] at h
      linarith [show 0 ≤ (2:ℝ)^(n+1) by positivity]
    exact hne (by rw [he,patchBandLow_fourier_zero _ _ h,patchBandLow_fourier_zero _ _ h',sub_self])

theorem patchBandPiece_telescope (n : ℕ) :
    ∑ j ∈ Finset.range (n+1), (patchBandPiece j : SchwartzMap E ℂ) = patchBandLow n := by
  induction n with
  | zero => simp [patchBandPiece]
  | succ n ih =>
    rw [Finset.sum_range_succ,ih]
    change patchBandLow n + (patchBandLow (n+1) - patchBandLow n) = _
    abel

theorem patchBandLow_integral (n : ℕ) :
    ∫ x, (patchBandLow n : SchwartzMap E ℂ) x = 1 := by
  have h := patchBandLow_fourier_one n (0:E) (by simp)
  rw [Real.fourierIntegral_eq'] at h
  simpa using h

theorem patchBandBase_integral : ∫ x, (patchBandBase : SchwartzMap E ℂ) x = 1 := by
  have h : 𝓕 (patchBandBase : SchwartzMap E ℂ) (0:E) = 1 := by
    rw [patchBandBase_fourier]
    exact patchBandSymbol_plateau 0 (by simp)
  rw [Real.fourierIntegral_eq'] at h
  simpa using h

theorem patchBandPiece_integral_succ (n : ℕ) :
    ∫ x, (patchBandPiece (n+1) : SchwartzMap E ℂ) x = 0 := by
  change ∫ x, (patchBandLow (n+1) : SchwartzMap E ℂ) x -
      (patchBandLow n : SchwartzMap E ℂ) x = 0
  rw [integral_sub (patchBandLow (n+1) : SchwartzMap E ℂ).integrable
    (patchBandLow n : SchwartzMap E ℂ).integrable,
    patchBandLow_integral,patchBandLow_integral,sub_self]


/-- The band density is actual convolution of the positive finite measure
with one signed Schwartz kernel; it is integrable and its Fourier
transform is the exact multiplier of the original measure transform. -/
theorem patchBandDensity_fourier (μ : Measure E) [IsFiniteMeasure μ]
    (K : SchwartzMap E ℂ) (r : E) :
    Integrable (patchBandDensity μ K) ∧
      𝓕 (patchBandDensity μ K) r = (𝓕 K) r * spatialMeasureFourier μ r :=
  ⟨patchBand_density_integrable μ K,patchBand_density_fourier μ K r⟩

theorem patchBandDensity_fourier_bound (μ : Measure E) [IsFiniteMeasure μ]
    (K : SchwartzMap E ℂ) (r : E) :
    ‖(𝓕 K) r * spatialMeasureFourier μ r‖ ≤ ∫ u, ‖patchBandDensity μ K u‖ := by
  rw [← (patchBandDensity_fourier μ K r).2,Real.fourierIntegral_eq']
  apply (norm_integral_le_integral_norm _).trans_eq
  apply integral_congr_ae
  filter_upwards [] with u
  change ‖spatialFourierChar u r * patchBandDensity μ K u‖ = _
  rw [norm_mul,spatialFourierChar_norm,one_mul]


/-- At any frequency in the j-th dyadic shell exactly the two adjacent
blocks recover the constant-one multiplier; the low block is used at
the first shell. -/
theorem patchBand_two_symbols (r : E) (j : ℕ)
    (hj : (2:ℝ)^j ≤ ‖r‖) (hj' : ‖r‖ ≤ (2:ℝ)^(j+1)) :
    𝓕 (patchBandPiece j : SchwartzMap E ℂ) r +
      𝓕 (patchBandPiece (j+1) : SchwartzMap E ℂ) r = 1 := by
  have hnext := patchBandLow_fourier_one (j+1) r hj'
  cases j with
  | zero =>
    change (𝓕 (patchBandLow 0 : SchwartzMap E ℂ)) r +
      𝓕 (patchBandPiece 1 : SchwartzMap E ℂ) r = 1
    rw [patchBandPiece_fourier_succ,← patchBandLow_fourier,← patchBandLow_fourier,hnext]
    ring
  | succ j =>
    have hprev := patchBandLow_fourier_zero j r hj
    rw [patchBandPiece_fourier_succ,patchBandPiece_fourier_succ,← patchBandLow_fourier,
      ← patchBandLow_fourier,← patchBandLow_fourier, hprev, hnext]
    ring

/-- Actual pointwise Fourier power decay of the original finite positive
measure follows from L¹ decay of its own signed dyadic band densities.
Only adjacent comparable bands enter the estimate. -/
theorem patchBand_measure_fourier_decay (μ : Measure E) [IsFiniteMeasure μ]
    (C α : ℝ) (hC : 0 ≤ C) (hα : 0 ≤ α)
    (hband : ∀ n, (∫ x, ‖patchBandDensity μ (patchBandPiece n) x‖) ≤
      C*((2:ℝ)^n)^(-α)) (r : E) (hr : 1 ≤ ‖r‖) :
    ‖spatialMeasureFourier μ r‖ ≤ 2*C*(‖r‖/2)^(-α) := by
  obtain ⟨j,hj,hj'⟩ := exists_nat_pow_near hr (by norm_num : (1:ℝ) < 2)
  have hsum := patchBand_two_symbols r j hj hj'.le
  let ν := spatialMeasureFourier μ r
  have he : ν = (𝓕 (patchBandPiece j : SchwartzMap E ℂ)) r * ν +
      (𝓕 (patchBandPiece (j+1) : SchwartzMap E ℂ)) r * ν := by
    rw [← add_mul,hsum,one_mul]
  have hj1 : ‖r‖/2 ≤ (2:ℝ)^j := by
    rw [pow_succ] at hj'
    linarith
  have hj2 : ‖r‖/2 ≤ (2:ℝ)^(j+1) := by
    rw [pow_succ]; linarith [show 0 ≤ (2:ℝ)^j by positivity]
  have hcmp (n : ℕ) (hn : ‖r‖/2 ≤ (2:ℝ)^n) :
      ((2:ℝ)^n)^(-α) ≤ (‖r‖/2)^(-α) :=
    Real.rpow_le_rpow_of_nonpos (by linarith) hn (neg_nonpos.mpr hα)
  calc
    ‖ν‖ = ‖(𝓕 (patchBandPiece j : SchwartzMap E ℂ)) r * ν +
      (𝓕 (patchBandPiece (j+1) : SchwartzMap E ℂ)) r * ν‖ := congrArg norm he
    _ ≤ ‖(𝓕 (patchBandPiece j : SchwartzMap E ℂ)) r * ν‖ +
      ‖(𝓕 (patchBandPiece (j+1) : SchwartzMap E ℂ)) r * ν‖ := norm_add_le _ _
    _ ≤ C*((2:ℝ)^j)^(-α) + C*((2:ℝ)^(j+1))^(-α) :=
      add_le_add ((patchBandDensity_fourier_bound μ _ r).trans (hband j))
        ((patchBandDensity_fourier_bound μ _ r).trans (hband (j+1)))
    _ ≤ C*(‖r‖/2)^(-α) + C*(‖r‖/2)^(-α) :=
      add_le_add (mul_le_mul_of_nonneg_left (hcmp j hj1) hC)
        (mul_le_mul_of_nonneg_left (hcmp (j+1) hj2) hC)
    _ = _ := by ring


/-- Change of variables for the actual signed low-frequency convolution
tested against a bounded continuous function, with no density
assumption on the original measure. -/
theorem patchBandLow_test_rescale (μ : Measure E) [IsFiniteMeasure μ]
    (φ : E → ℂ) (hφ : Continuous φ) (B : ℝ)
    (hB : ∀ x, ‖φ x‖ ≤ B) (n : ℕ) :
    (∫ u, patchBandDensity μ (patchBandLow n) u * φ u) =
      ∫ x, ∫ z, (patchBandBase : SchwartzMap E ℂ) z *
        φ (x + (((2:ℝ)^n)⁻¹ • z)) ∂volume ∂μ := by
  let Q : SchwartzMap E ℂ := patchBandLow n
  let F (x u : E) := Q (u-x) * φ u
  have hcont : Continuous (Function.uncurry F) := by unfold F; fun_prop
  have hInt : Integrable (Function.uncurry F) (μ.prod volume) := by
    apply (integrable_prod_iff hcont.measurable.aestronglyMeasurable).2
    have hs (x : E) : Integrable (fun u => ‖Q (u-x)‖ * B) :=
      (Q.integrable.norm.comp_sub_right x).mul_const B
    have hrow (x : E) : Integrable (fun u => F x u) := by
      apply (hs x).mono'
        (hcont.comp (continuous_const.prodMk continuous_id)).measurable.aestronglyMeasurable
      exact Filter.Eventually.of_forall (fun u => by
        change ‖Q (u-x) * φ u‖ ≤ ‖Q (u-x)‖ * B
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left (hB u) (norm_nonneg _))
    constructor
    · exact Filter.Eventually.of_forall hrow
    · apply (integrable_const ((∫ u, ‖Q u‖) * B)).mono'
      · exact (hcont.measurable.norm.stronglyMeasurable.integral_prod_right).aestronglyMeasurable
      · filter_upwards [] with x
        rw [Real.norm_of_nonneg (integral_nonneg (fun u => norm_nonneg _))]
        calc
          _ ≤ ∫ u, ‖Q (u-x)‖ * B := integral_mono (hrow x).norm (hs x)
            (fun u => by
              simp only [Function.uncurry,F,norm_mul]
              exact mul_le_mul_of_nonneg_left (hB u) (norm_nonneg _))
          _ = _ := by rw [integral_mul_const, integral_sub_right_eq_self (fun u : E => ‖Q u‖) x]
  have hscale (x : E) : (∫ w, Q w * φ (x+w)) =
      ∫ z, (patchBandBase : SchwartzMap E ℂ) z * φ (x + (((2:ℝ)^n)⁻¹ • z)) := by
    let R := (2:ℝ)^n
    have hR : 0 < R := by positivity
    let G (z : E) := (patchBandBase : SchwartzMap E ℂ) z * φ (x + R⁻¹ • z)
    have hG (w : E) : G (R • w) = (patchBandBase : SchwartzMap E ℂ) (R • w) * φ (x+w) := by
      unfold G
      rw [smul_smul,inv_mul_cancel₀ hR.ne',one_smul]
    calc
      _ = ((R^Module.finrank ℝ E : ℝ) : ℂ) * ∫ w, G (R • w) := by
        rw [← integral_const_mul]
        apply integral_congr_ae
        filter_upwards [] with w
        rw [show Q w = _ from patchBandLow_apply n w,hG]
        dsimp only [R]
        ring
      _ = ∫ z, G z := by
        rw [Measure.integral_comp_smul_of_nonneg volume G R (hR := hR.le)]
        rw [Complex.real_smul,Complex.ofReal_inv,← mul_assoc,mul_inv_cancel₀]
        · simp
        · exact_mod_cast pow_ne_zero (Module.finrank ℝ E) hR.ne'
  calc
    _ = ∫ u, ∫ x, F x u ∂μ := by simp_rw [patchBandDensity,F,integral_mul_const]; rfl
    _ = ∫ x, ∫ u, F x u ∂volume ∂μ := (integral_integral_swap hInt).symm
    _ = ∫ x, ∫ z, Q z * φ (x+z) ∂volume ∂μ := by
      apply integral_congr_ae
      filter_upwards [] with x
      rw [← integral_add_right_eq_self (F x) x]
      apply integral_congr_ae
      filter_upwards [] with z
      simp [F,add_comm z x]
    _ = _ := by simp_rw [hscale]

/-- The low-frequency convolutions converge weakly against every bounded
continuous complex test. This uses only the normalized fixed signed
Schwartz kernel and dominated convergence, not a density of μ. -/
theorem patchBandLow_weak_convergence (μ : Measure E) [IsFiniteMeasure μ]
    (φ : E → ℂ) (hφ : Continuous φ) (B : ℝ) (hB : ∀ x, ‖φ x‖ ≤ B) :
    Tendsto (fun n : ℕ => ∫ u, patchBandDensity μ (patchBandLow n) u * φ u)
      atTop (𝓝 (∫ x, φ x ∂μ)) := by
  let K : SchwartzMap E ℂ := patchBandBase
  let G (n : ℕ) (x z : E) := K z * φ (x + (((2:ℝ)^n)⁻¹ • z))
  have hGcont (n : ℕ) : Continuous (Function.uncurry (G n)) := by
    unfold G
    fun_prop
  have hlim (x z : E) : Tendsto (fun n : ℕ => G n x z) atTop (𝓝 (K z * φ x)) := by
    have hR : Tendsto (fun n : ℕ => ((2:ℝ)^n)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_pow_atTop_atTop_of_one_lt (by norm_num))
    have harg := (tendsto_const_nhds (x := x)).add (hR.smul (tendsto_const_nhds (x := z)))
    have harg' : Tendsto (fun n : ℕ => x + (((2:ℝ)^n)⁻¹ • z)) atTop (𝓝 x) := by
      simpa using harg
    exact tendsto_const_nhds.mul ((hφ.continuousAt (x := x)).tendsto.comp harg')
  have hrow (x : E) : Tendsto (fun n : ℕ => ∫ z, G n x z) atTop (𝓝 (φ x)) := by
    have hdc := tendsto_integral_of_dominated_convergence (μ := volume)
      (fun z : E => ‖K z‖ * B)
      (fun n => ((hGcont n).comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
      (K.integrable.norm.mul_const B)
      (fun n => Filter.Eventually.of_forall (fun z => by
        exact (norm_mul (K z) _).le.trans (mul_le_mul_of_nonneg_left (hB _) (norm_nonneg _))))
      (Filter.Eventually.of_forall (fun z => hlim x z))
    rw [integral_mul_const,show (∫ z, K z) = 1 from patchBandBase_integral,one_mul] at hdc
    exact hdc
  simp_rw [patchBandLow_test_rescale μ φ hφ B hB]
  change Tendsto (fun n => ∫ x, ∫ z, G n x z ∂volume ∂μ) atTop (𝓝 _)
  apply tendsto_integral_of_dominated_convergence (fun _ : E => ∫ z, ‖K z‖ * B)
  · intro n
    exact (hGcont n).measurable.stronglyMeasurable.integral_prod_right.aestronglyMeasurable
  · exact integrable_const _
  · intro n
    filter_upwards [] with x
    have hb (z : E) : ‖G n x z‖ ≤ ‖K z‖ * B := by
      change ‖K z * φ (x + (((2:ℝ)^n)⁻¹ • z))‖ ≤ _
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (hB _) (norm_nonneg _)
    have hi : Integrable (G n x) := (K.integrable.norm.mul_const B).mono'
      ((hGcont n).comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
      (Filter.Eventually.of_forall hb)
    exact (norm_integral_le_integral_norm _).trans
      (integral_mono hi.norm (K.integrable.norm.mul_const B) hb)
  · exact Filter.Eventually.of_forall hrow


theorem patchBandDensity_kernel_integrable (μ : Measure E) [IsFiniteMeasure μ]
    (K : SchwartzMap E ℂ) (x : E) : Integrable (fun y => K (x-y)) μ := by
  let B := SchwartzMap.seminorm ℝ 0 0 K
  apply (integrable_const B).mono'
  · exact (K.continuous.comp (continuous_const.sub continuous_id)).aestronglyMeasurable
  · exact Filter.Eventually.of_forall (fun y => by
      simpa [B] using SchwartzMap.norm_pow_mul_le_seminorm ℝ K 0 (x-y))

theorem patchBandDensity_telescope (μ : Measure E) [IsFiniteMeasure μ] (n : ℕ) (x : E) :
    ∑ j ∈ Finset.range (n+1), patchBandDensity μ (patchBandPiece j) x =
      patchBandDensity μ (patchBandLow n) x := by
  simp only [patchBandDensity]
  rw [← integral_finset_sum _ (fun j _ => patchBandDensity_kernel_integrable μ _ x)]
  apply integral_congr_ae
  filter_upwards [] with y
  have h := congrArg (fun a : SchwartzMap E ℂ => a (x-y)) (patchBandPiece_telescope (E := E) n)
  have hs (S : Finset ℕ) :
      (∑ j ∈ S, (patchBandPiece j : SchwartzMap E ℂ)) (x-y) =
        ∑ j ∈ S, (patchBandPiece j : SchwartzMap E ℂ) (x-y) := by
    classical
    induction S using Finset.induction_on with
    | empty => simp
    | insert a S ha ih => simp [Finset.sum_insert ha,SchwartzMap.add_apply,ih]
  exact (hs (Finset.range (n+1))).symm.trans h

/-- The L¹ elements used by the dyadic translation argument are the
actual signed convolutions. -/
def patchBandL1 (μ : Measure E) [IsFiniteMeasure μ] (n : ℕ) : Lp ℂ 1 (volume : Measure E) :=
  (memLp_one_iff_integrable.mpr (patchBandDensity_fourier μ (patchBandPiece n) 0).1).toLp _

theorem patchBandL1_coe (μ : Measure E) [IsFiniteMeasure μ] (n : ℕ) :
    (patchBandL1 μ n : E → ℂ) =ᵐ[volume] patchBandDensity μ (patchBandPiece n) :=
  MemLp.coeFn_toLp _

theorem patchBandL1_norm (μ : Measure E) [IsFiniteMeasure μ] (n : ℕ) :
    ‖patchBandL1 μ n‖ = ∫ x, ‖patchBandDensity μ (patchBandPiece n) x‖ := by
  rw [Lp.norm_def,eLpNorm_one_eq_lintegral_enorm,
    ← integral_norm_eq_lintegral_enorm (Lp.aestronglyMeasurable _)]
  apply integral_congr_ae
  filter_upwards [patchBandL1_coe μ n] with x hx
  rw [hx]

theorem patchBandL1_test_integrable (φ : E → ℂ) (hφ : Continuous φ)
    (B : ℝ) (hB : ∀ x, ‖φ x‖ ≤ B) (u : Lp ℂ 1 (volume : Measure E)) :
    Integrable (fun x => u x * φ x) := by
  have hu : Integrable (u : E → ℂ) := memLp_one_iff_integrable.mp (Lp.memLp u)
  apply (hu.norm.mul_const B).mono' (hu.aestronglyMeasurable.mul hφ.aestronglyMeasurable)
  exact Filter.Eventually.of_forall (fun x => (norm_mul _ _).le.trans
    (mul_le_mul_of_nonneg_left (hB x) (norm_nonneg _)))

/-- Integration against a bounded continuous test is a continuous linear
functional on the actual L¹ space. -/
def patchBandL1Test (φ : E → ℂ) (hφ : Continuous φ)
    (B : ℝ) (hB : ∀ x, ‖φ x‖ ≤ B) : Lp ℂ 1 (volume : Measure E) →L[ℂ] ℂ :=
  ({ toFun := fun u => ∫ x, u x * φ x
     map_add' := fun u v => by
       rw [← integral_add (patchBandL1_test_integrable φ hφ B hB u)
         (patchBandL1_test_integrable φ hφ B hB v)]
       apply integral_congr_ae
       filter_upwards [Lp.coeFn_add u v] with x hx
       rw [hx]
       simp [add_mul]
     map_smul' := fun c u => by
       simp only [RingHom.id_apply,smul_eq_mul]
       rw [← integral_const_mul]
       apply integral_congr_ae
       filter_upwards [Lp.coeFn_smul c u] with x hx
       rw [hx]
       simp [smul_eq_mul,mul_assoc] } :
      Lp ℂ 1 (volume : Measure E) →ₗ[ℂ] ℂ).mkContinuous B (fun u => by
    have hu : Integrable (u : E → ℂ) := memLp_one_iff_integrable.mp (Lp.memLp u)
    change ‖∫ x, u x * φ x‖ ≤ B*‖u‖
    calc
      _ ≤ ∫ x, ‖u x * φ x‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ x, ‖u x‖ * B := integral_mono
        (patchBandL1_test_integrable φ hφ B hB u).norm (hu.norm.mul_const B)
        (fun x => by rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hB x) (norm_nonneg _))
      _ = _ := by
        rw [integral_mul_const,Lp.norm_def,eLpNorm_one_eq_lintegral_enorm,
          ← integral_norm_eq_lintegral_enorm (Lp.aestronglyMeasurable u),mul_comm])

theorem patchBandL1Test_apply (φ : E → ℂ) (hφ : Continuous φ)
    (B : ℝ) (hB : ∀ x, ‖φ x‖ ≤ B) (u : Lp ℂ 1 (volume : Measure E)) :
    patchBandL1Test φ hφ B hB u = ∫ x, u x * φ x := rfl

/-- If the actual bands are L¹-summable, their Banach-space sum represents
the original positive measure against every bounded continuous test.
The low block Q₀ is included in the sum. -/
theorem patchBandL1_sum_test (μ : Measure E) [IsFiniteMeasure μ]
    (hS : Summable (fun n => ‖patchBandL1 μ n‖))
    (φ : E → ℂ) (hφ : Continuous φ) (B : ℝ) (hB : ∀ x, ‖φ x‖ ≤ B) :
    ∫ x, (∑' n, patchBandL1 μ n) x * φ x =
      ∫ x, φ x ∂μ := by
  let T := patchBandL1Test φ hφ B hB
  have hconv := (T.continuous.continuousAt (x := ∑' n, patchBandL1 μ n)).tendsto.comp
    (hS.of_norm.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1))
  have ht (n : ℕ) :
      T (∑ j ∈ Finset.range (n+1), patchBandL1 μ j) =
        ∫ x, patchBandDensity μ (patchBandLow n) x * φ x := by
    rw [map_sum]
    have he (j : ℕ) : T (patchBandL1 μ j) =
        ∫ x, patchBandDensity μ (patchBandPiece j) x * φ x := by
      rw [patchBandL1Test_apply]
      apply integral_congr_ae
      filter_upwards [patchBandL1_coe μ j] with x hx
      rw [hx]
    simp_rw [he]
    rw [← integral_finset_sum _ (fun j _ => by
      apply Integrable.congr (patchBandL1_test_integrable φ hφ B hB (patchBandL1 μ j))
      filter_upwards [patchBandL1_coe μ j] with x hx
      rw [hx])]
    apply integral_congr_ae
    filter_upwards [] with x
    rw [← Finset.sum_mul,patchBandDensity_telescope]
  change Tendsto (fun n : ℕ => T (∑ j ∈ Finset.range (n+1), patchBandL1 μ j))
    atTop (𝓝 (T (∑' n, patchBandL1 μ n))) at hconv
  simp_rw [ht] at hconv
  exact tendsto_nhds_unique hconv (patchBandLow_weak_convergence μ φ hφ B hB)


/-- The real part of the actual positive-measure band L¹ sum has a
measurable representative whose nonnegative density defines exactly the
original measure. Positivity follows from testing, not from positivity
of the Schwartz kernels. -/
theorem patchBandL1_sum_measure (μ : Measure E) [IsFiniteMeasure μ]
    (hS : Summable (fun n => ‖patchBandL1 μ n‖)) :
    ∃ g : E → ℝ, Measurable g ∧ Integrable g ∧
      (g =ᵐ[volume] fun x => ((∑' n, patchBandL1 μ n) x).re) ∧
      μ = volume.withDensity (fun x => ENNReal.ofReal (g x)) := by
  let u : Lp ℂ 1 (volume : Measure E) := ∑' n, patchBandL1 μ n
  have hu : Integrable (u : E → ℂ) := memLp_one_iff_integrable.mp (Lp.memLp u)
  let f : E → ℝ := fun x => (u x).re
  have hf : Integrable f := Complex.reCLM.integrable_comp hu
  let g := hf.aemeasurable.mk f
  have hm : Measurable g := hf.aemeasurable.measurable_mk
  have he : f =ᵐ[volume] g := hf.aemeasurable.ae_eq_mk
  have hg : Integrable g := hf.congr he
  refine ⟨g,hm,hg,he.symm,?_⟩
  apply measure_eq_withDensity_of_boundedContinuous_tests μ volume hm hg
  intro φ
  let ψ : E → ℂ := fun x => (φ x : ℂ)
  have hc : Continuous ψ := Complex.continuous_ofReal.comp φ.continuous
  have hb : ∀ x, ‖ψ x‖ ≤ ‖φ‖ := by
    intro x
    simpa [ψ] using φ.norm_coe_le_norm x
  have htest := patchBandL1_sum_test μ hS ψ hc ‖φ‖ hb
  have hI : Integrable (fun x => u x * ψ x) := patchBandL1_test_integrable ψ hc ‖φ‖ hb u
  have hr := congrArg Complex.re htest
  change RCLike.re (∫ x, u x * ψ x) = RCLike.re (∫ x, ψ x ∂μ) at hr
  rw [← integral_re hI,← integral_re (by
    apply (integrable_const ‖φ‖).mono' hc.aestronglyMeasurable
    exact Filter.Eventually.of_forall hb : Integrable ψ μ)] at hr
  have hr' : (∫ x, φ x * f x) = ∫ x, φ x ∂μ := by
    simpa [ψ,f,Complex.mul_re, mul_comm] using hr
  rw [← hr']
  apply integral_congr_ae
  filter_upwards [he] with x hx
  rw [hx]

end
end Falconer
