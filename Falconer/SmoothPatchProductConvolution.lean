import Falconer.SmoothPatchCutoffComparison
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Constructions.Pi

open Set MeasureTheory
open scoped FourierTransform InnerProductSpace ENNReal ContDiff
namespace Falconer
noncomputable section
variable {ι κ : Type*} [Fintype ι] [Fintype κ]

abbrev PatchEuclid (ι : Type*) [Fintype ι] := EuclideanSpace ℝ ι

/-- Product Lebesgue coordinates on a true Euclidean joint space. -/
def patchJointSplit : PatchEuclid (ι ⊕ κ) ≃ᵐ (PatchEuclid ι × PatchEuclid κ) :=
  (EuclideanSpace.measurableEquiv (ι ⊕ κ)).trans
    ((MeasurableEquiv.sumPiEquivProdPi (fun _ : ι ⊕ κ => ℝ)).trans
      ((EuclideanSpace.measurableEquiv ι).symm.prodCongr
        (EuclideanSpace.measurableEquiv κ).symm))

theorem patchJointSplit_volume :
    MeasurePreserving (patchJointSplit (ι := ι) (κ := κ)) volume
      ((volume : Measure (PatchEuclid ι)).prod volume) := by
  unfold patchJointSplit
  exact ((PiLp.volume_preserving_equiv_symm ι).prod
    (PiLp.volume_preserving_equiv_symm κ)).comp
    ((volume_measurePreserving_sumPiEquivProdPi (fun _ : ι ⊕ κ => ℝ)).comp
      (EuclideanSpace.volume_preserving_measurableEquiv (ι ⊕ κ)))

@[simp] theorem patchJointSplit_left_apply
    (x : PatchEuclid (ι ⊕ κ)) (i : ι) :
    (patchJointSplit x).1 i = x (Sum.inl i) := rfl

@[simp] theorem patchJointSplit_right_apply
    (x : PatchEuclid (ι ⊕ κ)) (i : κ) :
    (patchJointSplit x).2 i = x (Sum.inr i) := rfl

theorem patchJointSplit_sub (x y : PatchEuclid (ι ⊕ κ)) :
    patchJointSplit (x-y) = patchJointSplit x - patchJointSplit y := by
  rfl

theorem patchJointSplit_inner (x y : PatchEuclid (ι ⊕ κ)) :
    ⟪x,y⟫_ℝ = ⟪(patchJointSplit x).1,(patchJointSplit y).1⟫_ℝ +
      ⟪(patchJointSplit x).2,(patchJointSplit y).2⟫_ℝ := by
  simp only [PiLp.inner_apply,patchJointSplit_left_apply,patchJointSplit_right_apply,
    Fintype.sum_sum_type]

theorem patchJointSplit_char (x r : PatchEuclid (ι ⊕ κ)) :
    spatialFourierChar x r =
      spatialFourierChar (patchJointSplit x).1 (patchJointSplit r).1 *
      spatialFourierChar (patchJointSplit x).2 (patchJointSplit r).2 := by
  simp only [spatialFourierChar,patchJointSplit_inner x r,← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- Fourier integral of the actual separable function factors without
assuming an independent product norm is an inner-product norm. -/
theorem patchJointSplit_fourier (f : PatchEuclid ι → ℂ)
    (g : PatchEuclid κ → ℂ) (r : PatchEuclid (ι ⊕ κ)) :
    𝓕 (fun x : PatchEuclid (ι ⊕ κ) => f (patchJointSplit x).1 * g (patchJointSplit x).2) r =
      (𝓕 f) (patchJointSplit r).1 * (𝓕 g) (patchJointSplit r).2 := by
  simp only [Real.fourierIntegral_eq',smul_eq_mul]
  change (∫ x, spatialFourierChar x r * (f (patchJointSplit x).1 * g (patchJointSplit x).2)) =
    (∫ a, spatialFourierChar a (patchJointSplit r).1 * f a) *
    ∫ b, spatialFourierChar b (patchJointSplit r).2 * g b
  simp_rw [patchJointSplit_char]
  rw [← integral_prod_mul]
  rw [← patchJointSplit_volume.integral_comp (patchJointSplit (ι := ι) (κ := κ)).measurableEmbedding]
  apply integral_congr_ae
  filter_upwards [] with x
  ring

/-- Exact convolution factorization of a separable kernel on the pushforward
of the original product law. Neither factor is renormalized. -/
theorem patchJointSplit_convolution (μ : Measure (PatchEuclid ι)) [IsFiniteMeasure μ]
    (ν : Measure (PatchEuclid κ)) [IsFiniteMeasure ν]
    (f : PatchEuclid ι → ℂ) (g : PatchEuclid κ → ℂ)
    (x : PatchEuclid (ι ⊕ κ)) :
    (∫ y, f (patchJointSplit (x-y)).1 * g (patchJointSplit (x-y)).2
      ∂(Measure.map (patchJointSplit (ι := ι) (κ := κ)).symm (μ.prod ν))) =
      (∫ a, f ((patchJointSplit x).1-a) ∂μ) *
      (∫ b, g ((patchJointSplit x).2-b) ∂ν) := by
  rw [integral_map_equiv]
  simp_rw [patchJointSplit_sub,MeasurableEquiv.apply_symm_apply]
  exact integral_prod_mul (μ := μ) (ν := ν) (fun a => f ((patchJointSplit x).1-a)) (fun b => g ((patchJointSplit x).2-b))

/-- The measurable splitting is also a continuous linear equivalence. -/
def patchJointLinear : PatchEuclid (ι ⊕ κ) ≃L[ℝ] (PatchEuclid ι × PatchEuclid κ) :=
  (show PatchEuclid (ι ⊕ κ) ≃ₗ[ℝ] (PatchEuclid ι × PatchEuclid κ) from
    { toEquiv := (patchJointSplit (ι := ι) (κ := κ)).toEquiv
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }).toContinuousLinearEquiv

theorem patchJointLinear_apply (x : PatchEuclid (ι ⊕ κ)) :
    patchJointLinear x = patchJointSplit x := rfl

set_option maxHeartbeats 2000000 in
/-- The separable product of compact Fourier multipliers yields an actual
joint Schwartz kernel, with both physical factors and multiplier exact. -/
theorem patchJointSplit_exists_kernel
    (K : SchwartzMap (PatchEuclid ι) ℂ)
    (L : SchwartzMap (PatchEuclid κ) ℂ)
    (hK : HasCompactSupport (𝓕 K)) (hL : HasCompactSupport (𝓕 L)) :
    ∃ KL : SchwartzMap (PatchEuclid (ι ⊕ κ)) ℂ,
      (∀ x, KL x = K (patchJointSplit x).1 * L (patchJointSplit x).2) ∧
      ∀ r, (𝓕 KL) r = (𝓕 K) (patchJointSplit r).1 * (𝓕 L) (patchJointSplit r).2 := by
  let θ := SchwartzMap.fourierTransformCLM ℂ K
  let η := SchwartzMap.fourierTransformCLM ℂ L
  let m (r : PatchEuclid (ι ⊕ κ)) := θ (patchJointSplit r).1 * η (patchJointSplit r).2
  have hcont : Continuous (patchJointSplit (ι := ι) (κ := κ)) :=
    (patchJointLinear (ι := ι) (κ := κ)).continuous
  have hm : ContDiff ℝ ∞ m := by
    change ContDiff ℝ ∞ (fun r => θ (patchJointLinear r).1 * η (patchJointLinear r).2)
    have hl : ContDiff ℝ ∞ (patchJointLinear (ι := ι) (κ := κ)) := (patchJointLinear (ι := ι) (κ := κ)).contDiff
    exact (θ.smooth'.comp hl.fst).mul (η.smooth'.comp hl.snd)
  have hs : tsupport m ⊆ patchJointSplit ⁻¹' (tsupport (θ : PatchEuclid ι → ℂ) ×ˢ
      tsupport (η : PatchEuclid κ → ℂ)) := by
    apply closure_minimal
    · intro r hr
      have hne : θ (patchJointSplit r).1 * η (patchJointSplit r).2 ≠ 0 := hr
      exact ⟨subset_tsupport _ (fun h => hne (by simp [h])),
        subset_tsupport _ (fun h => hne (by simp [h]))⟩
    · exact ((isClosed_tsupport (θ : PatchEuclid ι → ℂ)).prod (isClosed_tsupport (η : PatchEuclid κ → ℂ))).preimage hcont
  have hc : HasCompactSupport m := by
    apply IsCompact.of_isClosed_subset _ (isClosed_tsupport m) hs
    exact (patchJointLinear (ι := ι) (κ := κ)).toHomeomorph.isCompact_preimage.mpr
      (hK.prod hL)
  let τ := compactSchwartzAmplitude m hm hc
  let KL := (SchwartzMap.fourierTransformCLE ℂ).symm τ
  have hθ : (𝓕 KL) = m := by
    have h := (SchwartzMap.fourierTransformCLE ℂ).apply_symm_apply τ
    exact congrArg (fun a : SchwartzMap (PatchEuclid (ι ⊕ κ)) ℂ => (a : PatchEuclid (ι ⊕ κ) → ℂ)) h
  refine ⟨KL,fun x => ?_,fun r => congrFun hθ r⟩
  have hInv : (KL : PatchEuclid (ι ⊕ κ) → ℂ) = 𝓕⁻ τ := SchwartzMap.fourierTransformCLE_symm_apply ℂ τ
  rw [congrFun hInv x]
  rw [Real.fourierIntegralInv_eq_fourierIntegral_neg]
  change 𝓕 m (-x) = _
  rw [patchJointSplit_fourier]
  change (𝓕 θ) (-(patchJointSplit x).1) * (𝓕 η) (-(patchJointSplit x).2) = _
  rw [← Real.fourierIntegralInv_eq_fourierIntegral_neg,← Real.fourierIntegralInv_eq_fourierIntegral_neg]
  have ht : (θ : PatchEuclid ι → ℂ) = 𝓕 K := rfl
  have he : (η : PatchEuclid κ → ℂ) = 𝓕 L := rfl
  rw [ht,he,K.integrable.fourier_inversion (ht ▸ θ.integrable) K.continuous.continuousAt,
    L.integrable.fourier_inversion (he ▸ η.integrable) L.continuous.continuousAt]

theorem patchJointSplit_norm_le (r : PatchEuclid (ι ⊕ κ)) :
    ‖(patchJointSplit r).1‖ ≤ ‖r‖ ∧ ‖(patchJointSplit r).2‖ ≤ ‖r‖ := by
  have h := patchJointSplit_inner r r
  simp only [real_inner_self_eq_norm_sq] at h
  constructor <;> nlinarith [sq_nonneg ‖(patchJointSplit r).1‖,sq_nonneg ‖(patchJointSplit r).2‖,
    norm_nonneg r,norm_nonneg (patchJointSplit r).1,norm_nonneg (patchJointSplit r).2]

set_option maxHeartbeats 2000000 in
/-- Actual original product-law test minus the test against two separately
convolved signed densities, with no joint convolution identity assumed. -/
theorem patchJointSplit_product_test_tail
    (μ : Measure (PatchEuclid ι)) [IsFiniteMeasure μ]
    (ν : Measure (PatchEuclid κ)) [IsFiniteMeasure ν]
    (K : SchwartzMap (PatchEuclid ι) ℂ) (L : SchwartzMap (PatchEuclid κ) ℂ)
    (hK : HasCompactSupport (𝓕 K)) (hL : HasCompactSupport (𝓕 L))
    (R : ℝ)
    (hpK : ∀ r, ‖r‖ ≤ R → (𝓕 K) (-r) = 1)
    (hpL : ∀ r, ‖r‖ ≤ R → (𝓕 L) (-r) = 1)
    (φ : SchwartzMap (PatchEuclid (ι ⊕ κ)) ℂ) :
    (∫ p, φ ((patchJointSplit (ι := ι) (κ := κ)).symm p) ∂(μ.prod ν)) -
    (∫ p, (∫ x, K (p.1-x) ∂μ) * (∫ y, L (p.2-y) ∂ν) *
      φ ((patchJointSplit (ι := ι) (κ := κ)).symm p)
      ∂((volume : Measure (PatchEuclid ι)).prod volume)) =
    ∫ r in {r : PatchEuclid (ι ⊕ κ) | R < ‖r‖},
      (𝓕 φ) r * spatialMeasureFourier
        (Measure.map (patchJointSplit (ι := ι) (κ := κ)).symm (μ.prod ν)) (-r) *
        (1 - (𝓕 K) (-(patchJointSplit r).1) * (𝓕 L) (-(patchJointSplit r).2)) := by
  obtain ⟨KL,hKL,hF⟩ := patchJointSplit_exists_kernel K L hK hL
  let e := patchJointSplit (ι := ι) (κ := κ)
  let jointμ := Measure.map e.symm (μ.prod ν)
  have hplateau (r : PatchEuclid (ι ⊕ κ)) (hr : ‖r‖ ≤ R) : (𝓕 KL) (-r) = 1 := by
    rw [hF]
    change (𝓕 K) (-(e r).1) * (𝓕 L) (-(e r).2) = 1
    rw [hpK _ ((patchJointSplit_norm_le r).1.trans hr),
      hpL _ ((patchJointSplit_norm_le r).2.trans hr),one_mul]
  have h1 : (∫ x, φ x ∂jointμ) = ∫ p, φ (e.symm p) ∂(μ.prod ν) := by
    dsimp only [jointμ]
    rw [integral_map_equiv]
  have h2 : (∫ u, (∫ x, KL (u-x) ∂jointμ) * φ u) =
      ∫ p, (∫ x, K (p.1-x) ∂μ) * (∫ y, L (p.2-y) ∂ν) * φ (e.symm p)
        ∂((volume : Measure (PatchEuclid ι)).prod volume) := by
    have hp : MeasurePreserving e volume ((volume : Measure (PatchEuclid ι)).prod volume) := patchJointSplit_volume
    rw [← hp.integral_comp e.measurableEmbedding]
    apply integral_congr_ae
    filter_upwards [] with u
    simp only [MeasurableEquiv.symm_apply_apply]
    simp_rw [hKL]
    congr 1
    exact patchJointSplit_convolution μ ν K L u
  rw [← h1,← h2,smoothPatch_convolution_test_tail jointμ KL φ R hplateau]
  apply integral_congr_ae
  filter_upwards [] with r
  rw [hF]
  rfl

theorem patchJointSplit_measure_fourier
    (μ : Measure (PatchEuclid ι)) [IsFiniteMeasure μ]
    (ν : Measure (PatchEuclid κ)) [IsFiniteMeasure ν]
    (r : PatchEuclid (ι ⊕ κ)) :
    spatialMeasureFourier (Measure.map (patchJointSplit (ι := ι) (κ := κ)).symm (μ.prod ν)) r =
    spatialMeasureFourier μ (patchJointSplit r).1 * spatialMeasureFourier ν (patchJointSplit r).2 := by
  unfold spatialMeasureFourier
  rw [integral_map_equiv]
  simp_rw [patchJointSplit_char,MeasurableEquiv.apply_symm_apply]
  exact integral_prod_mul (μ := μ) (ν := ν)
    (fun x => spatialFourierChar x (patchJointSplit r).1)
    (fun y => spatialFourierChar y (patchJointSplit r).2)

set_option maxHeartbeats 2000000 in
/-- The original product mass is the sole loss in the high-frequency
smoothing-tail estimate for two unit-bounded Fourier multipliers. -/
theorem patchJointSplit_product_test_tail_bound
    (μ : Measure (PatchEuclid ι)) [IsFiniteMeasure μ]
    (ν : Measure (PatchEuclid κ)) [IsFiniteMeasure ν]
    (K : SchwartzMap (PatchEuclid ι) ℂ) (L : SchwartzMap (PatchEuclid κ) ℂ)
    (hK : HasCompactSupport (𝓕 K)) (hL : HasCompactSupport (𝓕 L))
    (R : ℝ)
    (hpK : ∀ r, ‖r‖ ≤ R → (𝓕 K) (-r) = 1)
    (hpL : ∀ r, ‖r‖ ≤ R → (𝓕 L) (-r) = 1)
    (hbK : ∀ r, ‖(𝓕 K) r‖ ≤ 1)
    (hbL : ∀ r, ‖(𝓕 L) r‖ ≤ 1)
    (φ : SchwartzMap (PatchEuclid (ι ⊕ κ)) ℂ) :
    ‖(∫ p, φ ((patchJointSplit (ι := ι) (κ := κ)).symm p) ∂(μ.prod ν)) -
    (∫ p, (∫ x, K (p.1-x) ∂μ) * (∫ y, L (p.2-y) ∂ν) *
      φ ((patchJointSplit (ι := ι) (κ := κ)).symm p)
      ∂((volume : Measure (PatchEuclid ι)).prod volume))‖ₑ ≤
    ∫⁻ r in {r : PatchEuclid (ι ⊕ κ) | R < ‖r‖},
      ENNReal.ofReal (‖(𝓕 φ) r‖ * (μ.real univ * ν.real univ) * 2) := by
  rw [patchJointSplit_product_test_tail μ ν K L hK hL R hpK hpL φ]
  apply (enorm_integral_le_lintegral_enorm _).trans
  apply lintegral_mono
  intro r
  dsimp only
  rw [patchJointSplit_measure_fourier]
  simp only [← ofReal_norm_eq_enorm,norm_mul]
  apply ENNReal.ofReal_le_ofReal
  have hmul : ‖(𝓕 K) (-(patchJointSplit r).1)‖ * ‖(𝓕 L) (-(patchJointSplit r).2)‖ ≤ 1 := by
    simpa using mul_le_mul (hbK (-(patchJointSplit r).1)) (hbL (-(patchJointSplit r).2))
      (norm_nonneg _) (by norm_num : (0:ℝ) ≤ 1)
  have htwo : ‖1 - (𝓕 K) (-(patchJointSplit r).1) * (𝓕 L) (-(patchJointSplit r).2)‖ ≤ 2 := by
    apply (norm_sub_le _ _).trans
    rw [norm_one,norm_mul]
    linarith
  apply mul_le_mul _ htwo (norm_nonneg _) (by positivity)
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  exact mul_le_mul (spatialMeasureFourier_norm_le μ _) (spatialMeasureFourier_norm_le ν _)
    (norm_nonneg _) (by positivity)

end
end Falconer
