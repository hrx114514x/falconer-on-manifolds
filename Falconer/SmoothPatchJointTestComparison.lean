import Falconer.SmoothPatchGeometricTestTail
import Falconer.SmoothPatchProductConvolution
import Falconer.SmoothPatchSignedSmoothing
import Falconer.SmoothPatchCutoffTest
import Falconer.SmoothPatchEuclidCoords
import Mathlib.Logic.Equiv.Fin.Basic

/-! Exact joint coordinate and original-law comparison for compact
oscillatory tests. The joint Euclidean norm and the actual Haar
normalization are invariant under reindexing. -/
open Set MeasureTheory Filter Metric
open scoped FourierTransform ContDiff ENNReal InnerProductSpace Topology
namespace Falconer
noncomputable section

def patchJointReindex (m n : ℕ) :
    PatchEuclid (Fin m ⊕ Fin n) ≃ₗᵢ[ℝ] PatchEuclid (Fin (m+n)) :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ finSumFinEquiv

@[simp] theorem patchJointReindex_norm (m n : ℕ) (r : PatchEuclid (Fin m ⊕ Fin n)) :
    ‖patchJointReindex m n r‖ = ‖r‖ := (patchJointReindex m n).norm_map r

theorem patchJointReindex_measurePreserving (m n : ℕ) :
    MeasurePreserving (patchJointReindex m n) := (patchJointReindex m n).measurePreserving

/-- Isometric Fourier transport preserves both the Fourier sign and the
normalization of the volume measure. -/
theorem patchJointReindex_fourier (m n : ℕ)
    (f : PatchEuclid (Fin (m+n)) → ℂ) (r : PatchEuclid (Fin m ⊕ Fin n)) :
    (𝓕 (fun x => f (patchJointReindex m n x))) r =
      (𝓕 f) (patchJointReindex m n r) := by
  let e := patchJointReindex m n
  rw [Real.fourierIntegral_eq',Real.fourierIntegral_eq']
  rw [← e.measurePreserving.integral_comp e.toHomeomorph.measurableEmbedding]
  apply integral_congr_ae
  filter_upwards [] with x
  change Complex.exp ((↑(-2 * Real.pi * ⟪x,r⟫_ℝ) : ℂ) * Complex.I) * f (e x) =
    Complex.exp ((↑(-2 * Real.pi * ⟪e x,e r⟫_ℝ) : ℂ) * Complex.I) * f (e x)
  rw [e.inner_map_map]

theorem patchJointReindex_tail (m n : ℕ)
    (f : PatchEuclid (Fin (m+n)) → ℂ) (T : ℝ) (M : ℝ) :
    (∫⁻ r in {r : PatchEuclid (Fin m ⊕ Fin n) | T < ‖r‖},
      ENNReal.ofReal (‖(𝓕 (fun x => f (patchJointReindex m n x))) r‖ * M)) =
    ∫⁻ r in {r : PatchEuclid (Fin (m+n)) | T < ‖r‖}, ENNReal.ofReal (‖(𝓕 f) r‖ * M) := by
  let e := patchJointReindex m n
  simp_rw [patchJointReindex_fourier]
  have hS : ({r : PatchEuclid (Fin m ⊕ Fin n) | T < ‖r‖}) =
      e ⁻¹' {r : PatchEuclid (Fin (m+n)) | T < ‖r‖} := by
    ext r
    simp only [mem_setOf_eq,mem_preimage,e.norm_map]
  rw [hS]
  exact e.measurePreserving.setLIntegral_comp_preimage_emb e.toHomeomorph.measurableEmbedding
    (fun r => ENNReal.ofReal (‖(𝓕 f) r‖ * M)) {r | T < ‖r‖}

/-- All joint variables in the max-coordinate scalar IBP theorem correspond
to the genuine Euclidean product arguments by an explicit continuous linear
equivalence. -/
def patchJointChartCoords (m n : ℕ) :
    (Fin (m+n) → ℝ) ≃L[ℝ] (PatchEuclid (Fin m) × PatchEuclid (Fin n)) :=
  (patchEuclidCoords (m+n)).symm.trans
    ((patchJointReindex m n).symm.toContinuousLinearEquiv.trans patchJointLinear)

@[simp] theorem patchJointChartCoords_reindex (m n : ℕ)
    (p : PatchEuclid (Fin m ⊕ Fin n)) :
    patchJointChartCoords m n (patchEuclidCoords (m+n) (patchJointReindex m n p)) =
      patchJointSplit p := by
  simp [patchJointChartCoords,patchJointLinear_apply]

/-- Scaled kernels in the exact convolution identity are exactly the
independent signed physical densities used by the operator bound. -/
theorem smoothPatch_signedDensity_scaledKernel
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) (K KR : E → ℂ) (R : ℝ)
    (hKR : ∀ x, KR x = ((R^Module.finrank ℝ E : ℝ) : ℂ) * K (R • x)) (u : E) :
    (∫ x, KR (u-x) ∂μ) = smoothPatchSignedDensity μ K R u := by
  simp only [smoothPatchSignedDensity,hKR,Complex.real_smul]

/-- The original law is exactly the uncut distance phase if both cutoff
plateaus carry full marginal mass. The smoothed test retains the cutoff
and is compared to this original, unmodified law. -/
theorem smoothPatch_joint_scaled_test_error
    {m n : ℕ} (μ : Measure (PatchEuclid (Fin m))) [IsFiniteMeasure μ]
    (ν : Measure (PatchEuclid (Fin n))) [IsFiniteMeasure ν]
    (K : SchwartzMap (PatchEuclid (Fin m)) ℂ)
    (L : SchwartzMap (PatchEuclid (Fin n)) ℂ)
    (hK : HasCompactSupport (𝓕 K)) (hL : HasCompactSupport (𝓕 L))
    (D R τ : ℝ) (hR : 0 < R) (hD : 0 < D)
    (hpK : ∀ r, ‖r‖ ≤ D → (𝓕 K) (-r) = 1)
    (hpL : ∀ r, ‖r‖ ≤ D → (𝓕 L) (-r) = 1)
    (hbK : ∀ r, ‖(𝓕 K) r‖ ≤ 1)
    (hbL : ∀ r, ‖(𝓕 L) r‖ ≤ 1)
    (f : PatchEuclid (Fin m) × PatchEuclid (Fin n) → ℝ)
    (A : PatchEuclid (Fin m) × PatchEuclid (Fin n) → ℂ)
    (hA : ∀ᵐ p ∂(μ.prod ν), A p = 1)
    (φ : SchwartzMap (PatchEuclid (Fin m ⊕ Fin n)) ℂ)
    (hφ : ∀ p : PatchEuclid (Fin m) × PatchEuclid (Fin n),
      φ ((patchJointSplit (ι := Fin m) (κ := Fin n)).symm p) =
        Complex.exp (Complex.I * ((-2*Real.pi*R*τ*f p : ℝ) : ℂ)) * A p) :
    ‖(∫ p, Complex.exp (Complex.I * ((-2*Real.pi*R*τ*f p : ℝ) : ℂ)) ∂(μ.prod ν)) -
      (∫ p, smoothPatchSignedDensity μ K R p.1 * smoothPatchSignedDensity ν L R p.2 *
        (Complex.exp (Complex.I * ((-2*Real.pi*R*τ*f p : ℝ) : ℂ)) * A p)
        ∂((volume : Measure (PatchEuclid (Fin m))).prod volume))‖ₑ ≤
    ∫⁻ r in {r : PatchEuclid (Fin m ⊕ Fin n) | D*R < ‖r‖},
      ENNReal.ofReal (‖(𝓕 φ) r‖ * (μ.real univ * ν.real univ) * 2) := by
  obtain ⟨KR,hKR,hFR⟩ := smoothPatch_exists_scaled_kernel K R hR
  obtain ⟨LR,hLR,hFL⟩ := smoothPatch_exists_scaled_kernel L R hR
  have hpc (r : PatchEuclid (Fin m)) (hr : ‖r‖ ≤ D*R) :
      (𝓕 KR) (-r) = 1 := by
    rw [hFR,smul_neg]
    apply hpK
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hR),mul_comm,← div_eq_mul_inv]
    exact (div_le_iff₀ hR).mpr hr
  have hpd (r : PatchEuclid (Fin n)) (hr : ‖r‖ ≤ D*R) :
      (𝓕 LR) (-r) = 1 := by
    rw [hFL,smul_neg]
    apply hpL
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hR),mul_comm,← div_eq_mul_inv]
    exact (div_le_iff₀ hR).mpr hr
  have hcKR : HasCompactSupport (𝓕 KR) := by
    let e := (LinearEquiv.smulOfNeZero ℝ (PatchEuclid (Fin m)) R⁻¹
      (inv_ne_zero hR.ne')).toContinuousLinearEquiv
    have he : (𝓕 KR) = fun x => (𝓕 K) (e x) := funext hFR
    unfold HasCompactSupport
    rw [he, show tsupport (fun x => (𝓕 K) (e x)) = e ⁻¹' tsupport (𝓕 K) by
      change closure (e ⁻¹' Function.support (𝓕 K)) = e ⁻¹' closure (Function.support (𝓕 K))
      exact (e.toHomeomorph.isOpenMap.preimage_closure_eq_closure_preimage e.continuous _).symm]
    exact e.toHomeomorph.isCompact_preimage.mpr hK
  have hcLR : HasCompactSupport (𝓕 LR) := by
    let e := (LinearEquiv.smulOfNeZero ℝ (PatchEuclid (Fin n)) R⁻¹
      (inv_ne_zero hR.ne')).toContinuousLinearEquiv
    have he : (𝓕 LR) = fun x => (𝓕 L) (e x) := funext hFL
    unfold HasCompactSupport
    rw [he, show tsupport (fun x => (𝓕 L) (e x)) = e ⁻¹' tsupport (𝓕 L) by
      change closure (e ⁻¹' Function.support (𝓕 L)) = e ⁻¹' closure (Function.support (𝓕 L))
      exact (e.toHomeomorph.isOpenMap.preimage_closure_eq_closure_preimage e.continuous _).symm]
    exact e.toHomeomorph.isCompact_preimage.mpr hL
  have H := patchJointSplit_product_test_tail_bound μ ν KR LR hcKR hcLR (D*R) hpc hpd
    (fun r => hFR r ▸ hbK _) (fun r => hFL r ▸ hbL _) φ
  have heq : (∫ p, φ ((patchJointSplit (ι := Fin m) (κ := Fin n)).symm p) ∂(μ.prod ν)) =
      ∫ p, Complex.exp (Complex.I * ((-2*Real.pi*R*τ*f p : ℝ) : ℂ)) ∂(μ.prod ν) := by
    apply integral_congr_ae
    filter_upwards [hA] with p hp
    rw [hφ,hp,mul_one]
  simp_rw [heq, smoothPatch_signedDensity_scaledKernel μ K KR R hKR,
    smoothPatch_signedDensity_scaledKernel ν L LR R hLR,hφ] at H
  exact H

/-- Distribution comparison for actual local product-chart phase and
two cutoffs, at every positive scale and bounded shell frequency. The
large compact Fourier plateau is selected only once, from the actual
phase and cutoffs. The signed smoothing kernels themselves then stay
fixed, and physical dilation supplies the scale. -/
theorem smoothPatch_local_chart_actual_error
    {m n : ℕ}
    (x : PatchEuclid (Fin m)) (y : PatchEuclid (Fin (n+1)))
    (r s a b H : ℝ) (hr : 0 < r) (hrs : r < s)
    (hsa : s < a) (hab : a < b) (hbH : b < H)
    (f : PatchEuclid (Fin m) × PatchEuclid (Fin (n+1)) → ℝ)
    (hf : ContDiffOn ℝ ∞ f (ball x H ×ˢ ball y H))
    (j : ℕ) (hj : 0 < j) :
    let β : ContDiffBump x := ⟨r,s,hr,hrs⟩
    let γ : ContDiffBump y := ⟨r,s,hr,hrs⟩
    ∃ K : SchwartzMap (PatchEuclid (Fin m)) ℂ,
      ∃ L : SchwartzMap (PatchEuclid (Fin (n+1))) ℂ,
        ∃ C : ℝ≥0∞, C < ⊤ ∧
        ∀ (μ : Measure (PatchEuclid (Fin m))) [IsFiniteMeasure μ]
          (ν : Measure (PatchEuclid (Fin (n+1)))) [IsFiniteMeasure ν],
          (∀ᵐ u ∂μ, u ∈ closedBall x r) → (∀ᵐ v ∂ν, v ∈ closedBall y r) →
          ∀ R τ : ℝ, 0 < R → |τ| ≤ 2 →
          ‖(∫ p, Complex.exp (Complex.I * ((-2*Real.pi*R*τ*f p : ℝ) : ℂ)) ∂(μ.prod ν)) -
          (∫ p, smoothPatchSignedDensity μ K R p.1 * smoothPatchSignedDensity ν L R p.2 *
            (Complex.exp (Complex.I * ((-2*Real.pi*R*τ*f p : ℝ) : ℂ)) *
              ((β p.1 * γ p.2 : ℝ) : ℂ))
            ∂((volume : Measure (PatchEuclid (Fin m))).prod volume))‖ₑ ≤
          C * ENNReal.ofReal ((μ.real univ * ν.real univ)*2/R^j) := by
  dsimp only
  let β : ContDiffBump x := ⟨r,s,hr,hrs⟩
  let γ : ContDiffBump y := ⟨r,s,hr,hrs⟩
  obtain ⟨g,hg,_,hgc,heq⟩ := smoothPatch_extend_product_phase x y a b H
    (hr.trans (hrs.trans hsa)) hab hbH f hf
  let P := PatchEuclid (Fin m) × PatchEuclid (Fin (n+1))
  let A₀ : P → ℂ := fun p => ((β p.1 * γ p.2 : ℝ) : ℂ)
  have hA₀ : ContDiff ℝ ∞ A₀ := Complex.ofRealCLM.contDiff.comp
    ((β.contDiff.comp contDiff_fst).mul (γ.contDiff.comp contDiff_snd))
  have hcA₀ : HasCompactSupport A₀ := by
    unfold HasCompactSupport tsupport
    have he : Function.support A₀ = Function.support (fun p : P => β p.1 * γ p.2) := by
      ext p
      exact not_congr Complex.ofReal_eq_zero
    rw [he]
    exact smoothPatch_product_bump_compact β γ
  let E := Fin (m+(n+1)) → ℝ
  let e := patchJointChartCoords m (n+1)
  let G : E → ℝ := g ∘ e
  let A : E → ℂ := A₀ ∘ e
  have hG : ContDiff ℝ ∞ G := hg.comp e.contDiff
  have hAg : ContDiff ℝ ∞ A := hA₀.comp e.contDiff
  have hcG : HasCompactSupport G := by
    unfold HasCompactSupport tsupport
    change IsCompact (closure (e.toHomeomorph ⁻¹' Function.support g))
    rw [← e.toHomeomorph.isOpenMap.preimage_closure_eq_closure_preimage e.continuous]
    exact e.toHomeomorph.isCompact_preimage.mpr hgc
  have hcA : HasCompactSupport A := by
    unfold HasCompactSupport tsupport
    change IsCompact (closure (e.toHomeomorph ⁻¹' Function.support A₀))
    rw [← e.toHomeomorph.isOpenMap.preimage_closure_eq_closure_preimage e.continuous]
    exact e.toHomeomorph.isCompact_preimage.mpr hcA₀
  obtain ⟨c,hc⟩ := hcA.exists_bound_of_continuousOn (continuous_id : Continuous (id : E → E)).continuousOn
  let B := max c 0 + 1
  have hB : 0 < B := by dsimp [B]; positivity
  have hsA : tsupport A ⊆ patchSliceBox (fun _ : Fin (m+(n+1)) => Ioo (-B) B) := by
    intro p hp i _
    have hp' : ‖p‖ ≤ c := hc p hp
    have hi : |p i| ≤ ‖p‖ := by simpa only [Real.norm_eq_abs] using (norm_le_pi_norm p i)
    have hi' : |p i| < B := (hi.trans hp').trans_lt (by dsimp [B]; linarith [le_max_left c 0])
    exact abs_lt.mp hi'
  obtain ⟨D,hD,C,hC,hTail⟩ := patchGeometricTest_integrated_tail
    G A hG hcG hAg hcA B hB hsA j hj
  obtain ⟨K,hK,hpK,hbK⟩ := smoothPatch_exists_compact_multiplier (E := PatchEuclid (Fin m)) D
    (zero_lt_one.trans_le hD)
  obtain ⟨L,hL,hpL,hbL⟩ := smoothPatch_exists_compact_multiplier (E := PatchEuclid (Fin (n+1))) D
    (zero_lt_one.trans_le hD)
  refine ⟨K,L,C,hC,?_⟩
  intro μ _ ν _ hμ hν R τ hR hτ
  let ψ := patchGeometricSchwartzTest G A R τ hG hAg hcA
  let φ := SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (patchJointReindex m (n+1)).toContinuousLinearEquiv ψ
  have hφ (p : P) : φ ((patchJointSplit (ι := Fin m) (κ := Fin (n+1))).symm p) =
      Complex.exp (Complex.I * ((-2*Real.pi*R*τ*f p : ℝ) : ℂ)) * A₀ p := by
    have he' : e (patchEuclidCoords (m+(n+1))
        (patchJointReindex m (n+1) ((patchJointSplit (ι := Fin m) (κ := Fin (n+1))).symm p))) = p := by
      rw [patchJointChartCoords_reindex,MeasurableEquiv.apply_symm_apply]
    simp only [φ,SchwartzMap.compCLMOfContinuousLinearEquiv_apply,Function.comp_apply,
      LinearIsometryEquiv.coe_toContinuousLinearEquiv,ψ,patchGeometricSchwartzTest,
      compactSchwartzAmplitude_apply,patchGeometricTest,G,A,he']
    by_cases hz : A₀ p = 0
    · simp [hz]
    · have hβ : β p.1 ≠ 0 := by intro h; exact hz (by simp [A₀,h])
      have hγ : γ p.2 ≠ 0 := by intro h; exact hz (by simp [A₀,h])
      have hβ' : p.1 ∈ ball x s := by
        have hh : p.1 ∈ Function.support β := hβ
        rwa [β.support_eq] at hh
      have hγ' : p.2 ∈ ball y s := by
        have hh : p.2 ∈ Function.support γ := hγ
        rwa [γ.support_eq] at hh
      rw [(heq p ⟨ball_subset_ball hsa.le hβ',ball_subset_ball hsa.le hγ'⟩).eq_of_nhds]
      congr 2
      ring
  have hplateau : ∀ᵐ p ∂(μ.prod ν), A₀ p = 1 := by
    have hmem : ∀ᵐ p ∂(μ.prod ν), p ∈ closedBall x r ×ˢ closedBall y r := by
      apply (Measure.ae_prod_mem_iff_ae_ae_mem (isClosed_closedBall.measurableSet.prod
        isClosed_closedBall.measurableSet)).mpr
      filter_upwards [hμ] with u hu
      filter_upwards [hν] with v hv
      exact ⟨hu,hv⟩
    filter_upwards [hmem] with p hp
    simp [A₀,β.one_of_mem_closedBall hp.1,γ.one_of_mem_closedBall hp.2]
  have hh := smoothPatch_joint_scaled_test_error μ ν K L hK hL D R τ hR
    (zero_lt_one.trans_le hD) hpK hpL hbK hbL f A₀ hplateau φ hφ
  have ht : (∫⁻ r in {r : PatchEuclid (Fin m ⊕ Fin (n+1)) | D*R < ‖r‖},
        ENNReal.ofReal (‖(𝓕 φ) r‖ * (μ.real univ * ν.real univ) * 2)) =
      ∫⁻ r in {r : PatchEuclid (Fin (m+(n+1))) | D*R < ‖r‖},
        ENNReal.ofReal (‖(𝓕 (patchGeometricTest G A R τ)) r‖ * (μ.real univ * ν.real univ) * 2) := by
    simp_rw [mul_assoc]
    exact patchJointReindex_tail m (n+1) (patchGeometricTest G A R τ) (D*R) _
  rw [ht] at hh
  have hM : 0 ≤ μ.real univ * ν.real univ := by positivity
  have h := hTail R τ (μ.real univ * ν.real univ) 2 hR hτ hM (by norm_num)
    (fun _ => ((μ.real univ * ν.real univ : ℝ) : ℂ)) (fun _ => (2:ℂ))
    (fun _ => by rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hM]) (fun _ => by norm_num)
  apply hh.trans
  simpa only [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hM,abs_of_nonneg (show 0 ≤ μ.real univ by positivity),abs_of_nonneg (show 0 ≤ ν.real univ by positivity),Complex.norm_ofNat] using h

end
end Falconer
