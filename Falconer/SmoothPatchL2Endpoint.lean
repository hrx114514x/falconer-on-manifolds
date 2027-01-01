import Falconer.Dyadic
import Falconer.CompactSchwartzAmplitude
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Falconer.SchwartzMeasureSmoothing
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import Mathlib.Tactic

/-! Charged-patch squared-shell endpoint. The strict dimensional
exponent yields summable Fourier energy, without assuming the Fourier
transform is globally integrable. -/
open Set MeasureTheory Filter Metric
open scoped Manifold ContDiff Topology
open scoped ENNReal InnerProductSpace FourierTransform ComplexConjugate
namespace Falconer
noncomputable section

theorem smoothPatch_shell_exponent_negative (k : ℕ) (s : ℝ)
    (hk : 2 ≤ k) (hs : (k : ℝ)*2-1 < 2*s) : (k : ℝ)+1-2*s < 0 := by
  have hk' : (2:ℝ) ≤ k := by exact_mod_cast hk
  linarith

theorem smoothPatch_posShell_energy_lt_top
    (f : ℝ → ℝ≥0∞) (C : ℝ) (k : ℕ) (s : ℝ)
    (hk : 2 ≤ k) (hs : (k : ℝ)*2-1 < 2*s) (hC : 0 ≤ C)
    (hshell : ∀ n : ℕ, (∫⁻ r in dyadicBand id n, f r) ≤
        ENNReal.ofReal (C*((2:ℝ)^((k:ℝ)+1-2*s))^n)) :
    (∫⁻ r in {r : ℝ | 1 ≤ r}, f r) < ⊤ := by
  change (∫⁻ r in {r : ℝ | 1 ≤ id r}, f r) < ⊤
  rw [← iUnion_dyadicBand id]
  exact (lintegral_iUnion_le _ _).trans_lt
    (dyadic_tsum_lt_top_of_le (smoothPatch_shell_exponent_negative k s hk hs) hC hshell)

/-- The Fourier integral of a positive finite measure has conjugate
symmetry, including the zero frequency. -/
theorem smoothPatch_measureFourier_neg (μ : Measure ℝ) (r : ℝ) :
    spatialMeasureFourier μ (-r) = conj (spatialMeasureFourier μ r) := by
  unfold spatialMeasureFourier
  rw [← integral_conj]
  apply integral_congr_ae
  filter_upwards [] with x
  simp only [spatialFourierChar, inner_neg_right, ← Complex.exp_conj, map_mul,
    Complex.conj_ofReal, Complex.conj_I]
  congr 1
  push_cast
  ring

/-- Reflection turns the positive tail bound into the full signed tail
bound, and the bounded central interval contributes finite mass. -/
theorem smoothPatch_even_energy_lt_top (f : ℝ → ℝ≥0∞) (M : ℝ≥0∞)
    (hM : M < ⊤) (heven : ∀ r, f (-r) = f r)
    (hbounded : ∀ r, f r ≤ M)
    (hpos : (∫⁻ r in {r : ℝ | 1 ≤ r}, f r) < ⊤) :
    (∫⁻ r, f r) < ⊤ := by
  let U : Set ℝ := {r | 1 ≤ r}
  let N : Set ℝ := {r | r ≤ -1}
  let B := Icc (-1:ℝ) 1
  have hneg : (∫⁻ r in N, f r) = ∫⁻ r in U, f r := by
    have h := (Measure.measurePreserving_neg (volume : Measure ℝ)).setLIntegral_comp_preimage_emb
      (measurableEmbedding_neg : MeasurableEmbedding (fun x : ℝ => -x)) f N
    have hpre : (fun x : ℝ => -x) ⁻¹' N = U := by ext x; simp [N,U]
    rw [hpre] at h
    simpa only [heven] using h.symm
  have hB : (∫⁻ r in B, f r) < ⊤ :=
    (lintegral_mono hbounded).trans_lt (by
      simp only [lintegral_const, Measure.restrict_apply_univ]
      exact ENNReal.mul_lt_top hM (isCompact_Icc.measure_lt_top))
  have hcover : U ∪ N ∪ B = univ := by
    ext x
    simp only [mem_union, U,N,B,mem_setOf_eq,mem_Icc,mem_univ,iff_true]
    by_cases hx : x ≤ -1
    · exact Or.inl (Or.inr hx)
    · by_cases hy : 1 ≤ x
      · exact Or.inl (Or.inl hy)
      · exact Or.inr ⟨by linarith,by linarith⟩
  rw [← Measure.restrict_univ (μ := (volume : Measure ℝ)), ← hcover]
  refine (lintegral_union_le _ _ _).trans_lt (ENNReal.add_lt_top.mpr ⟨?_,hB⟩)
  exact (lintegral_union_le _ _ _).trans_lt (ENNReal.add_lt_top.mpr ⟨hpos,hneg ▸ hpos⟩)

/-- The actual Fourier transform of the positive distance measure lies
in L² after the manuscript's positive squared shell estimate. -/
theorem smoothPatch_measureFourier_memLp_two (μ : Measure ℝ) [IsFiniteMeasure μ]
    (C : ℝ) (k : ℕ) (s : ℝ)
    (hk : 2 ≤ k) (hs : (k : ℝ)*2-1 < 2*s) (hC : 0 ≤ C)
    (hshell : ∀ n : ℕ, (∫⁻ r in dyadicBand id n, ‖spatialMeasureFourier μ r‖ₑ^2) ≤
      ENNReal.ofReal (C*((2:ℝ)^((k:ℝ)+1-2*s))^n)) :
    MemLp (spatialMeasureFourier μ) 2 volume := by
  have hm : AEStronglyMeasurable (spatialMeasureFourier μ) volume := (spatialMeasureFourier_measurable μ).aestronglyMeasurable
  refine ⟨hm,?_⟩
  rw [eLpNorm_eq_eLpNorm' (by norm_num : (2:ℝ≥0∞) ≠ 0) ENNReal.ofNat_ne_top]
  unfold eLpNorm'
  norm_num only [ENNReal.toReal_ofNat]
  apply ENNReal.rpow_lt_top_of_nonneg (by positivity)
  simp_rw [show (2:ℝ) = (2:ℕ) by norm_num, ENNReal.rpow_natCast]
  apply (smoothPatch_even_energy_lt_top (fun r => ‖spatialMeasureFourier μ r‖ₑ^2)
    (ENNReal.ofReal ((μ.real univ)^2)) ENNReal.ofReal_lt_top ?_ ?_
    (smoothPatch_posShell_energy_lt_top _ C k s hk hs hC hshell)).ne
  · intro r
    change ‖spatialMeasureFourier μ (-r)‖ₑ^2 = ‖spatialMeasureFourier μ r‖ₑ^2
    rw [smoothPatch_measureFourier_neg]
    simp
  · intro r
    change ‖spatialMeasureFourier μ r‖ₑ^2 ≤ ENNReal.ofReal ((μ.real univ)^2)
    rw [ENNReal.ofReal_pow (by positivity : 0 ≤ μ.real univ), ← ofReal_norm]
    exact pow_le_pow_left' (ENNReal.ofReal_le_ofReal (spatialMeasureFourier_norm_le μ r)) _

/-- Direct Schwartz Parseval from the Fourier flip identity and inversion,
rather than assuming an L² Plancherel extension. -/
theorem smoothPatch_schwartz_parseval (φ : SchwartzMap ℝ ℂ) :
    (∫ r, ‖(𝓕 φ) r‖^2) = ∫ x, ‖φ x‖^2 := by
  let ψ := SchwartzMap.fourierTransformCLM ℂ φ
  have hψ : (ψ : ℝ → ℂ) = 𝓕 φ := rfl
  have hc : ∀ x : ℝ, 𝓕 (fun r => conj (ψ r)) x = conj (𝓕⁻ ψ x) := by
    intro x
    rw [Real.fourierIntegral_eq',Real.fourierIntegralInv_eq',←integral_conj]
    apply integral_congr_ae
    filter_upwards [] with r
    simp only [smul_eq_mul,map_mul,← Complex.exp_conj,Complex.conj_ofReal,Complex.conj_I]
    congr 2
    push_cast
    ring
  have hflip := VectorFourier.integral_fourierIntegral_smul_eq_flip
    (L := innerₗ ℝ) (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ))
    Real.continuous_fourierChar
    (continuous_fst.inner continuous_snd) φ.integrable (Complex.conjCLE.toContinuousLinearMap.integrable_comp ψ.integrable)
  have hfl : (innerₗ ℝ : ℝ →ₗ[ℝ] ℝ →ₗ[ℝ] ℝ).flip = innerₗ ℝ := by
    apply LinearMap.ext
    intro a
    apply LinearMap.ext
    intro b
    change ⟪b,a⟫_ℝ = ⟪a,b⟫_ℝ
    exact real_inner_comm a b
  have he : (∫ r, (𝓕 φ) r * conj (ψ r)) =
      ∫ x, φ x * conj (𝓕⁻ ψ x) := by
    rw [hfl] at hflip
    simp only [smul_eq_mul, Complex.conjCLE_apply] at hflip
    change (∫ r, (𝓕 φ) r * conj (ψ r)) = ∫ x, φ x * 𝓕 (fun r => conj (ψ r)) x at hflip
    simpa only [hc] using hflip
  have hi : ∀ x : ℝ, 𝓕⁻ ψ x = φ x := by
    intro x
    rw [hψ]
    exact φ.integrable.fourier_inversion (hψ ▸ ψ.integrable) φ.continuous.continuousAt
  simp_rw [hi] at he
  have hψ' : ∀ r, ψ r = (𝓕 φ) r := fun r => congrFun hψ r
  simp_rw [hψ', Complex.mul_conj, Complex.normSq_eq_norm_sq] at he
  have he' : ((∫ r, ‖(𝓕 φ) r‖^2 : ℝ) : ℂ) = ((∫ x, ‖φ x‖^2 : ℝ) : ℂ) := by
    simpa only [← Complex.ofReal_pow, integral_complex_ofReal] using he
  exact Complex.ofReal_injective he'

/-- Inversion against the finite positive measure itself; the product
Fubini integrand is integrable by the Schwartz L¹ norm. -/
theorem smoothPatch_measure_schwartz_test (μ : Measure ℝ) [IsFiniteMeasure μ]
    (φ : SchwartzMap ℝ ℂ) :
    (∫ x, φ x ∂μ) = ∫ r, (𝓕 φ) r * spatialMeasureFourier μ (-r) := by
  let ψ := SchwartzMap.fourierTransformCLM ℂ φ
  have hψ : (ψ : ℝ → ℂ) = 𝓕 φ := rfl
  let F (r x : ℝ) := ψ r * spatialFourierChar x (-r)
  have hnorm (r x : ℝ) : ‖F r x‖ = ‖ψ r‖ := by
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
  have hInv (x : ℝ) : (∫ r, F r x) = φ x := by
    calc
      _ = Real.fourierIntegralInv ψ x := by
        rw [Real.fourierIntegralInv_eq']
        apply integral_congr_ae
        filter_upwards [] with r
        simp [F,spatialFourierChar,inner_neg_right,real_inner_comm,smul_eq_mul]
        rw [mul_comm (ψ r)]
        congr 1; ring
      _ = φ x := by
        rw [hψ]
        exact φ.integrable.fourier_inversion (hψ ▸ ψ.integrable) φ.continuous.continuousAt
  calc
    _ = ∫ x, ∫ r, F r x ∂volume ∂μ := by simp_rw [hInv]
    _ = ∫ r, ∫ x, F r x ∂μ := (integral_integral_swap hInt).symm
    _ = _ := by
      simp_rw [F, integral_const_mul, spatialMeasureFourier, show ∀ r, ψ r = (𝓕 φ) r from fun r => congrFun hψ r]

/-- The desired L² boundedness of the measure on Schwartz tests follows
directly from the actual energy, Schwartz inversion and Hölder. -/
theorem smoothPatch_measure_schwartz_bound (μ : Measure ℝ) [IsFiniteMeasure μ]
    (hL2 : MemLp (spatialMeasureFourier μ) 2 volume)
    (φ : SchwartzMap ℝ ℂ) :
    ‖∫ x, φ x ∂μ‖ ≤
      (∫ x, ‖φ x‖^2) ^ (1/2:ℝ) *
      (∫ r, ‖spatialMeasureFourier μ r‖^2) ^ (1/2:ℝ) := by
  let ψ := SchwartzMap.fourierTransformCLM ℂ φ
  have hψ : (ψ : ℝ → ℂ) = 𝓕 φ := rfl
  rw [smoothPatch_measure_schwartz_test]
  have he (r : ℝ) : ‖spatialMeasureFourier μ (-r)‖ = ‖spatialMeasureFourier μ r‖ := by
    rw [smoothPatch_measureFourier_neg]; simp
  calc
    _ ≤ ∫ r, ‖(𝓕 φ) r * spatialMeasureFourier μ (-r)‖ := norm_integral_le_integral_norm _
    _ = ∫ r, ‖(𝓕 φ) r‖ * ‖spatialMeasureFourier μ r‖ := by simp_rw [norm_mul,he]
    _ ≤ (∫ r, ‖(𝓕 φ) r‖^2) ^ (1/2:ℝ) *
        (∫ r, ‖spatialMeasureFourier μ r‖^2) ^ (1/2:ℝ) := by
      have hp : (2:ℝ).HolderConjugate 2 := by norm_num [Real.holderConjugate_iff]
      have h1 : MemLp (𝓕 φ) 2 volume := hψ ▸ ψ.memLp 2
      have h := integral_mul_norm_le_Lp_mul_Lq hp
        (by simpa using h1 : MemLp (𝓕 φ) (ENNReal.ofReal 2) volume)
        (by simpa using hL2 : MemLp (spatialMeasureFourier μ) (ENNReal.ofReal 2) volume)
      simpa [Real.rpow_two] using h
    _ = _ := by rw [smoothPatch_schwartz_parseval]

/-- On a compact Lebesgue-null set, smooth cutoffs in shrinking open
thickenings force the original positive measure to vanish. This avoids
needing a Plancherel extension to all L² functions. -/
theorem smoothPatch_compact_null_of_schwartz_bound (μ : Measure ℝ) [IsFiniteMeasure μ]
    (C : ℝ) (hC : 0 ≤ C)
    (hbound : ∀ φ : SchwartzMap ℝ ℂ, ‖∫ x, φ x ∂μ‖ ≤
      (∫ x, ‖φ x‖^2)^(1/2:ℝ)*C)
    (K : Set ℝ) (hK : IsCompact K) (hnull : volume K = 0) : μ K = 0 := by
  obtain ⟨δ,hδ,hδK⟩ := hK.exists_isCompact_cthickening
  have hlim : Tendsto (fun r => volume (cthickening r K)) (𝓝 (0:ℝ)) (𝓝 0) := by
    rw [← hnull]
    exact tendsto_measure_cthickening_of_isClosed ⟨δ,hδ,hδK.measure_lt_top.ne⟩ hK.isClosed
  let q (r : ℝ) := ((volume (cthickening r K)).toReal)^(1/2:ℝ)*C
  have hq : Tendsto q (𝓝 (0:ℝ)) (𝓝 0) := by
    have ht := (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp hlim
    have ht' : Tendsto (fun r => (volume (cthickening r K)).toReal) (𝓝 (0:ℝ)) (𝓝 0) := by simpa using ht
    simpa [q] using ((ht'.rpow_const (by norm_num : (0:ℝ) ≠ 0 ∨ 0 ≤ (1/2:ℝ))).mul_const C)
  have hlocal : ∀ r ∈ Ioo 0 δ, μ.real K ≤ q r := by
    intro r hr
    let U := thickening r K
    obtain ⟨g,hg,hgr,hgs,hg1⟩ := exists_msmooth_support_eq_eq_one_iff (𝓘(ℝ,ℝ))
      (isOpen_thickening (δ := r) (E := K)) hK.isClosed (self_subset_thickening hr.1 K)
    have hgcd : ContDiff ℝ ∞ g := hg.contDiff
    let f : ℝ → ℂ := fun x => g x
    have hfc : ContDiff ℝ ∞ f := Complex.ofRealCLM.contDiff.comp hgcd
    have hfs : Function.support f = U := by
      ext x; change (f x ≠ 0) ↔ x ∈ U
      rw [show U = Function.support g from hgs.symm]
      simp [f,Function.mem_support]
    have hcomp : HasCompactSupport f := by
      unfold HasCompactSupport tsupport
      rw [hfs]
      exact hδK.of_isClosed_subset isClosed_closure
        ((closure_thickening_subset_cthickening r K).trans (cthickening_mono hr.2.le K))
    let φ := compactSchwartzAmplitude f hfc hcomp
    have hφ (x : ℝ) : φ x = (g x : ℂ) := rfl
    have hgl (x : ℝ) : 0 ≤ g x := (hgr (mem_range_self x)).1
    have hgu (x : ℝ) : g x ≤ 1 := (hgr (mem_range_self x)).2
    have hgi : Integrable g μ := hgcd.continuous.integrable_of_hasCompactSupport
      (by
        unfold HasCompactSupport tsupport
        rw [hgs]
        exact hδK.of_isClosed_subset isClosed_closure
          ((closure_thickening_subset_cthickening r K).trans (cthickening_mono hr.2.le K)))
    have h1 : μ.real K ≤ ∫ x, g x ∂μ := by
      have hb : ∀ x, K.indicator (fun _ : ℝ => (1:ℝ)) x ≤ g x := by
        intro x; by_cases hx : x ∈ K
        · simp [hx,(hg1 x).mp hx]
        · simpa [hx] using hgl x
      have hi := integral_mono ((integrable_const (1:ℝ)).indicator hK.measurableSet) hgi hb
      simpa [integral_indicator hK.measurableSet] using hi
    have h1' : μ.real K ≤ ‖∫ x, φ x ∂μ‖ := by
      simp_rw [hφ, integral_complex_ofReal, Complex.norm_real, Real.norm_eq_abs]
      exact h1.trans (le_abs_self _)
    have h2 : (∫ x, ‖φ x‖^2) ≤ (volume (cthickening r K)).toReal := by
      have hKfin : IsCompact (cthickening r K) := hδK.of_isClosed_subset
        isClosed_cthickening (cthickening_mono hr.2.le K)
      have hI : Integrable (fun x => ‖φ x‖^2) := (memLp_two_iff_integrable_sq_norm
        φ.continuous.aestronglyMeasurable).mp (φ.memLp 2)
      have hI' : Integrable ((cthickening r K).indicator (fun _ : ℝ => (1:ℝ))) := by
        rw [integrable_indicator_iff isClosed_cthickening.measurableSet]
        exact integrableOn_const.mpr (Or.inr hKfin.measure_lt_top)
      have hb : ∀ x, ‖φ x‖^2 ≤ (cthickening r K).indicator (fun _ => (1:ℝ)) x := by
        intro x
        by_cases hx : x ∈ cthickening r K
        · rw [indicator_of_mem hx, hφ, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hgl x)]
          nlinarith [hgl x, hgu x]
        · have hxU : x ∉ U := fun hh => hx (thickening_subset_cthickening r K hh)
          have hzero : g x = 0 := by
            by_contra hn
            apply hxU
            change x ∈ thickening r K
            rw [← hgs]
            exact hn
          simp [hx,hφ,hzero]
      simpa [integral_indicator isClosed_cthickening.measurableSet,measureReal_def] using integral_mono hI hI' hb
    calc
      _ ≤ ‖∫ x, φ x ∂μ‖ := h1'
      _ ≤ (∫ x, ‖φ x‖^2) ^ (1/2:ℝ) * C := hbound φ
      _ ≤ q r := mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (integral_nonneg (fun _ => by positivity)) h2 (by norm_num)) hC
  have hq' : Tendsto q (𝓝[>] (0:ℝ)) (𝓝 0) := hq.mono_left nhdsWithin_le_nhds
  have hh : ∀ᶠ r in 𝓝[>] (0:ℝ), μ.real K ≤ q r := by
    have hmem : ∀ᶠ r in 𝓝[>] (0:ℝ), r ∈ Ioo 0 δ := Ioo_mem_nhdsGT hδ
    exact hmem.mono hlocal
  exact (measureReal_eq_zero_iff (measure_ne_top μ K)).mp (le_antisymm (ge_of_tendsto hq' hh) measureReal_nonneg)

/-- The charged-patch squared-shell estimate implies absolute continuity
of the original finite measure. Besov and pointwise decay are separate. -/
theorem smoothPatch_measure_absolutelyContinuous_of_shell
    (μ : Measure ℝ) [IsFiniteMeasure μ]
    (C : ℝ) (k : ℕ) (s : ℝ)
    (hk : 2 ≤ k) (hs : (k : ℝ)*2-1 < 2*s) (hC : 0 ≤ C)
    (hshell : ∀ n : ℕ, (∫⁻ r in dyadicBand id n, ‖spatialMeasureFourier μ r‖ₑ^2) ≤
      ENNReal.ofReal (C*((2:ℝ)^((k:ℝ)+1-2*s))^n)) : μ ≪ volume := by
  have hL2 := smoothPatch_measureFourier_memLp_two μ C k s hk hs hC hshell
  refine Measure.AbsolutelyContinuous.mk (fun A hA hnull => ?_)
  rw [hA.measure_eq_iSup_isCompact μ]
  apply le_antisymm _ bot_le
  simp only [iSup_le_iff]
  intro K hKA hK
  exact le_of_eq (smoothPatch_compact_null_of_schwartz_bound μ _ (by positivity)
    (smoothPatch_measure_schwartz_bound μ hL2) K hK (measure_mono_null hKA hnull))

/-- The precise annuli used in the charged-patch argument contain the
dyadic bands above. No separate negative-frequency assumption. -/
theorem smoothPatch_measure_density_of_annular_energy
    (μ : Measure ℝ) [IsFiniteMeasure μ]
    (C : ℝ) (k : ℕ) (s : ℝ)
    (hk : 2 ≤ k) (hs : (k : ℝ)*2-1 < 2*s) (hC : 0 ≤ C)
    (hshell : ∀ n : ℕ, (∫⁻ r in Icc ((2:ℝ)^n/2) (2*(2:ℝ)^n),
        ‖spatialMeasureFourier μ r‖ₑ^2) ≤
      ENNReal.ofReal (C*(((2:ℝ)^n)^((k:ℝ)+1-2*s)))) :
    μ ≪ volume ∧ volume.withDensity (μ.rnDeriv volume) = μ := by
  have ha : μ ≪ volume := by
    apply smoothPatch_measure_absolutelyContinuous_of_shell μ C k s hk hs hC
    intro n
    have hsub : dyadicBand (id : ℝ → ℝ) n ⊆
        Icc ((2:ℝ)^n/2) (2*(2:ℝ)^n) := by
      intro r hr
      change (2:ℝ)^n ≤ r ∧ r < (2:ℝ)^(n+1) at hr
      constructor
      · exact (div_le_self (by positivity : 0 ≤ (2:ℝ)^n) (by norm_num)).trans hr.1
      · simpa [pow_succ,mul_comm] using hr.2.le
    calc
      _ ≤ ∫⁻ r in Icc ((2:ℝ)^n/2) (2*(2:ℝ)^n), ‖spatialMeasureFourier μ r‖ₑ^2 :=
        lintegral_mono_set hsub
      _ ≤ _ := (hshell n).trans_eq (by
        rw [← Real.rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 2), mul_comm (n:ℝ),
          Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2)])
  exact ⟨ha,Measure.withDensity_rnDeriv_eq μ volume ha⟩

end
end Falconer
