import Falconer.SmoothPatchLocalPhaseRank
import Falconer.SmoothPatchActualBesov
import Falconer.SmoothPatchActualRankEnergy
import Falconer.SmoothPatchJointTestComparison
import Falconer.SmoothPatchChargedEndpoint
import Falconer.SmoothPatchWindowEnergy
import Falconer.SmoothPatchOscillatoryAdjoint

/-! Connect the original distance law to the actual signed smoothing
approximant. The approximant uses the product of the original marginal
smoothings, not a separately stipulated annular comparison. -/
open Set MeasureTheory Filter Metric
open scoped ContDiff ENNReal InnerProductSpace Topology FourierTransform
namespace Falconer
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The actual Fourier comparison test against the two signed smoothings. -/
def patchRankLawIntegrand
    {x y : E} (β : ContDiffBump x) (γ : ContDiffBump y)
    (f : E × E → ℝ) (h₁ h₂ : E → ℂ) (R τ : ℝ) (p : E × E) : ℂ :=
  h₁ p.1 * h₂ p.2 *
    (Complex.exp (Complex.I * ((-2*Real.pi*R*τ*f p : ℝ) : ℂ)) *
      ((β p.1 * γ p.2 : ℝ) : ℂ))

def patchRankLawApprox
    {x y : E} (β : ContDiffBump x) (γ : ContDiffBump y)
    (f : E × E → ℝ) (h₁ h₂ : E → ℂ) (R τ : ℝ) : ℂ :=
  ∫ p, patchRankLawIntegrand β γ f h₁ h₂ R τ p
    ∂((volume : Measure E).prod volume)

theorem patchRankLawIntegrand_measurable
    {x y : E} (β : ContDiffBump x) (γ : ContDiffBump y)
    (f : E × E → ℝ) (hf : Measurable f)
    (h₁ h₂ : E → ℂ) (hh₁ : Measurable h₁) (hh₂ : Measurable h₂) (R τ : ℝ) :
    Measurable (patchRankLawIntegrand β γ f h₁ h₂ R τ) := by
  have hβ := β.continuous.measurable
  have hγ := γ.continuous.measurable
  unfold patchRankLawIntegrand
  fun_prop

theorem patchRankLawIntegrand_bound
    {x y : E} (β : ContDiffBump x) (γ : ContDiffBump y)
    (f : E × E → ℝ) (h₁ h₂ : E → ℂ) (R τ : ℝ) (p : E × E) :
    ‖patchRankLawIntegrand β γ f h₁ h₂ R τ p‖ ≤ ‖h₁ p.1‖ * ‖h₂ p.2‖ := by
  unfold patchRankLawIntegrand
  simp only [norm_mul,mul_comm Complex.I,Complex.norm_exp_ofReal_mul_I,mul_one,one_mul,
    Complex.norm_real,Real.norm_eq_abs]
  rw [abs_of_nonneg β.nonneg,abs_of_nonneg γ.nonneg]
  exact mul_le_of_le_one_right (by positivity)
    (mul_le_mul β.le_one γ.le_one γ.nonneg zero_le_one |>.trans (by norm_num))

/-- No regularity in the signed densities themselves is required for
continuity in the bounded radial-frequency parameter. Their L¹ product
is a genuine dominating function. -/
theorem patchRankLawApprox_continuous
    {x y : E} (β : ContDiffBump x) (γ : ContDiffBump y)
    (f : E × E → ℝ) (hf : Measurable f)
    (h₁ h₂ : E → ℂ) (hh₁ : Measurable h₁) (hh₂ : Measurable h₂)
    (hi₁ : Integrable h₁) (hi₂ : Integrable h₂) (R : ℝ) :
    Continuous (patchRankLawApprox β γ f h₁ h₂ R) := by
  have hb := hi₁.norm.mul_prod hi₂.norm
  unfold patchRankLawApprox
  apply continuous_of_dominated (bound := fun p : E × E => ‖h₁ p.1‖ * ‖h₂ p.2‖)
  · intro τ
    exact (patchRankLawIntegrand_measurable β γ f hf h₁ h₂ hh₁ hh₂ R τ).aestronglyMeasurable
  · intro τ
    exact Eventually.of_forall (patchRankLawIntegrand_bound β γ f h₁ h₂ R τ)
  · exact hb
  · filter_upwards [] with p
    unfold patchRankLawIntegrand
    fun_prop

theorem patchRankLawIntegrand_integrable
    {x y : E} (β : ContDiffBump x) (γ : ContDiffBump y)
    (f : E × E → ℝ) (hf : Measurable f)
    (h₁ h₂ : E → ℂ) (hh₁ : Measurable h₁) (hh₂ : Measurable h₂)
    (hi₁ : Integrable h₁) (hi₂ : Integrable h₂) (R τ : ℝ) :
    Integrable (patchRankLawIntegrand β γ f h₁ h₂ R τ)
      ((volume : Measure E).prod volume) := by
  apply (hi₁.norm.mul_prod hi₂.norm).mono'
    (patchRankLawIntegrand_measurable β γ f hf h₁ h₂ hh₁ hh₂ R τ).aestronglyMeasurable
  exact Eventually.of_forall (patchRankLawIntegrand_bound β γ f h₁ h₂ R τ)

/-- The full product integral equals the restricted operator pair test,
because the hard support rectangles contain the two smooth cutoffs.
Fubini applies to the actual integrable function. -/
theorem patchRankLawApprox_operator
    {x y : E} (β : ContDiffBump x) (γ : ContDiffBump y)
    (f : E × E → ℝ) (hf : Measurable f)
    (h₁ h₂ : E → ℂ) (hh₁ : Measurable h₁) (hh₂ : Measurable h₂)
    (hi₁ : Integrable h₁) (hi₂ : Integrable h₂)
    (S T : Set E) (hS : ball x β.rOut ⊆ S) (hT : ball y γ.rOut ⊆ T) (R τ : ℝ) :
    patchRankLawApprox β γ f h₁ h₂ R τ =
      patchSmoothedPair (volume.restrict S) (volume.restrict T)
        (smoothPatchOscillatoryAmplitude (2*Real.pi*R)
          (fun q : (E × ℝ) × E => q.1.2 * f (q.2,q.1.1))
          (fun q => ((β q.2 * γ q.1.1 : ℝ) : ℂ))) h₁ h₂ τ := by
  have hzero (p : E × E) (hp : p ∉ S ×ˢ T) :
      patchRankLawIntegrand β γ f h₁ h₂ R τ p = 0 := by
    by_cases h : p.1 ∈ S
    · have hn : p.2 ∉ T := fun hh => hp ⟨h,hh⟩
      have hz : γ p.2 = 0 := by
        by_contra hh
        apply hn
        apply hT
        rw [← γ.support_eq]
        exact hh
      simp [patchRankLawIntegrand,hz]
    · have hz : β p.1 = 0 := by
        by_contra hh
        apply h
        apply hS
        rw [← β.support_eq]
        exact hh
      simp [patchRankLawIntegrand,hz]
  have hint : Integrable (patchRankLawIntegrand β γ f h₁ h₂ R τ)
      ((volume.restrict S).prod (volume.restrict T)) := by
    rw [Measure.prod_restrict]
    exact (patchRankLawIntegrand_integrable β γ f hf h₁ h₂ hh₁ hh₂ hi₁ hi₂ R τ).restrict
  unfold patchRankLawApprox
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hzero,
    ← Measure.prod_restrict,integral_prod_symm _ hint]
  unfold patchSmoothedPair smoothPatchOperator
  apply integral_congr_ae
  filter_upwards [] with v
  rw [← integral_mul_const]
  apply integral_congr_ae
  filter_upwards [] with u
  unfold patchRankLawIntegrand smoothPatchOscillatoryAmplitude
  have he : Complex.I * ((-2*Real.pi*R*τ*f (u,v) : ℝ) : ℂ) =
      ((-(2*Real.pi*R) : ℝ) : ℂ) * Complex.I * ((τ*f (u,v) : ℝ) : ℂ) := by
    push_cast
    ring
  rw [he]
  ring

/-- Bounded extended-norm comparison errors convert to real inverse
powers with no hidden division-by-zero (R is positive). -/
theorem patchRankLaw_enorm_error_real (z : ℂ) (C : ℝ≥0∞) (hC : C < ⊤)
    (M R : ℝ) (hM : 0 ≤ M) (hR : 0 < R) (j : ℕ)
    (h : ‖z‖ₑ ≤ C * ENNReal.ofReal (M/R^j)) :
    ‖z‖ ≤ (C.toReal*M)*R^(-(j:ℝ)) := by
  rw [← ofReal_norm_eq_enorm,← ENNReal.ofReal_toReal hC.ne,
    ← ENNReal.ofReal_mul (ENNReal.toReal_nonneg)] at h
  have hh := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp h
  rw [Real.rpow_neg hR.le,Real.rpow_natCast]
  simpa [div_eq_mul_inv,mul_assoc] using hh

/-- A Tonelli-energy approximant gives the actual positive annular shell
bound, with no continuity or energy assumption on the measure beyond the
original finite law. -/
theorem patchRankLaw_shell_lintegral_approx
    (μ : Measure ℝ) [IsFiniteMeasure μ]
    (g : ℝ → ℝ → ℂ) (k s ℓ A B : ℝ)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hℓ : -2*ℓ ≤ k-2*s)
    (hg : ∀ R ≥ 1, ContinuousOn (g R) (Icc ((1:ℝ)/2) 2))
    (happrox : ∀ R ≥ 1, (∫⁻ τ in Ioc ((1:ℝ)/2) 2, ‖g R τ‖ₑ^2) ≤
      ENNReal.ofReal (A*R^(k-2*s)))
    (herr : ∀ R ≥ 1, ∀ τ ∈ Icc ((1:ℝ)/2) 2,
      ‖spatialMeasureFourier μ (R*τ)-g R τ‖ ≤ B*R^(-ℓ)) :
    ∀ R ≥ 1, (∫⁻ r in Icc (R/2) (2*R), ‖spatialMeasureFourier μ r‖ₑ ^ 2) ≤
      ENNReal.ofReal ((2*A+3*B^2)*R^(k+1-2*s)) := by
  apply smoothPatch_shell_of_approximation μ g k s ℓ A B hA hB hℓ hg _ herr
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
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity : 0 ≤ A*R^(k-2*s))).mp h

/-- A compact supported pair law has a bounded real image under its
continuous local phase. -/
theorem patchRankLaw_compact_support
    (μ ν : Measure E) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (f : E × E → ℝ) (hf : Continuous f) (x y : E) (r : ℝ)
    (hμ : ∀ᵐ u ∂μ, u ∈ closedBall x r) (hν : ∀ᵐ v ∂ν, v ∈ closedBall y r) :
    ∃ M ≥ (0:ℝ), ∀ᵐ a ∂((μ.prod ν).map f), a ∈ Icc (-M) M := by
  obtain ⟨M,hM⟩ := ((isCompact_closedBall x r).prod (isCompact_closedBall y r)).exists_bound_of_continuousOn hf.continuousOn
  refine ⟨max M 0,le_max_right _ _,?_⟩
  change Icc (-max M 0) (max M 0) ∈ ae ((μ.prod ν).map f)
  rw [mem_ae_map_iff hf.measurable.aemeasurable isClosed_Icc.measurableSet]
  have hmem : ∀ᵐ p ∂(μ.prod ν), p ∈ closedBall x r ×ˢ closedBall y r := by
    apply (Measure.ae_prod_mem_iff_ae_ae_mem
      (isClosed_closedBall.measurableSet.prod isClosed_closedBall.measurableSet)).mpr
    filter_upwards [hμ] with u hu
    filter_upwards [hν] with v hv
    exact ⟨hu,hv⟩
  filter_upwards [hmem] with p hp
  apply abs_le.mp
  rw [← Real.norm_eq_abs]
  exact (hM p hp).trans (le_max_left _ _)

set_option maxHeartbeats 3000000 in
/-- On a globally smooth distance chart whose actual mixed derivative has
full input rank at the anchor throughout the positive shell, every
original Frostman product law carried by a sufficiently small pair of
closed subcharts satisfies the genuine annular Fourier estimate.
No shell bound, smoothing error or quantitative derivative minor is an
independent premise. -/
theorem smoothPatch_actual_rank_local_law {n : ℕ}
    (f : RankEuclid (n+1) × RankEuclid (n+1) → ℝ)
    (u₀ v₀ : RankEuclid (n+1)) (hf : ContDiff ℝ ∞ f)
    (hrank : ∀ t : PatchShell,
      Function.Injective (fderiv ℝ (fun v =>
        fderiv ℝ (fun w : RankEuclid (n+1) × ℝ => w.2 * f (v,w.1)) (v₀,t.1)) u₀)) :
    ∃ e > 0, ∀ (μ : Measure (RankEuclid (n+1))) [IsFiniteMeasure μ]
      (ν : Measure (RankEuclid (n+1))) [IsFiniteMeasure ν]
      (s B₁ B₂ : ℝ), 0 ≤ s → 0 ≤ B₁ → 0 ≤ B₂ →
      (∀ x a, 0 < a → μ (closedBall x a) ≤ ENNReal.ofReal (B₁*a^s)) →
      (∀ x a, 0 < a → ν (closedBall x a) ≤ ENNReal.ofReal (B₂*a^s)) →
      (∀ᵐ u ∂μ, u ∈ closedBall u₀ (e/4)) →
      (∀ᵐ v ∂ν, v ∈ closedBall v₀ (e/4)) →
      ∃ D ≥ (0:ℝ), ∃ M ≥ (0:ℝ),
        (∀ᵐ a ∂((μ.prod ν).map f), a ∈ Icc (-M) M) ∧
        (∀ R ≥ 1, (∫⁻ r in Icc (R/2) (2*R),
          ‖spatialMeasureFourier ((μ.prod ν).map f) r‖ₑ^2) ≤
            ENNReal.ofReal (D*R^((n+1:ℕ)+1-(2*s):ℝ))) ∧
        (2 ≤ n+1 → ((n+1:ℕ):ℝ)*2-1 < 2*s →
          ((μ.prod ν).map f) ≪ volume ∧
          volume.withDensity (((μ.prod ν).map f).rnDeriv volume) = ((μ.prod ν).map f)) := by
  let E := RankEuclid (n+1)
  let φ : (E × ℝ) × E → ℝ := fun q => q.1.2 * f (q.2,q.1.1)
  have hφ : ContDiff ℝ ∞ φ :=
    (contDiff_snd.comp contDiff_fst).mul (hf.comp (contDiff_snd.prodMk (contDiff_fst.comp contDiff_fst)))
  obtain ⟨e,α,β,he,hαi,hαo,hβi,hβo,hEnergy⟩ :=
    patchActualRank_smoothed_energy φ v₀ u₀ hφ hrank
  refine ⟨e,he,?_⟩
  intro μ _ ν _ s B₁ B₂ hs hB₁ hB₂ hF₁ hF₂ hμ hν
  obtain ⟨j,hj⟩ := exists_nat_gt (max s 0)
  have hjp : 0 < j := by exact_mod_cast ((le_max_right s 0).trans_lt hj)
  have hjs : -2*(j:ℝ) ≤ ((n+1:ℕ):ℝ)-2*s := by
    have hh := (le_max_left s 0).trans_lt hj
    have hn : (0:ℝ) ≤ ((n+1:ℕ):ℝ) := by positivity
    linarith
  let a : ℝ := 3*e/4
  let b : ℝ := e
  let H : ℝ := 2*e
  have hr : 0 < e/4 := by positivity
  have hrs : e/4 < e/2 := by linarith
  obtain ⟨K,L,C,hC,hError⟩ := smoothPatch_local_chart_actual_error u₀ v₀ (e/4) (e/2) a b H
    hr hrs (by dsimp [a]; linarith) (by dsimp [a,b]; linarith) (by dsimp [b,H]; linarith)
    f hf.contDiffOn j hjp
  let α' : ContDiffBump u₀ := ⟨e/4,e/2,hr,hrs⟩
  let β' : ContDiffBump v₀ := ⟨e/4,e/2,hr,hrs⟩
  have hα : α = α' := by
    cases α
    simp only [α',ContDiffBump.mk.injEq]
    exact ⟨hαi,hαo⟩
  have hβ : β = β' := by
    cases β
    simp only [β',ContDiffBump.mk.injEq]
    exact ⟨hβi,hβo⟩
  obtain ⟨D,hD,hE⟩ := hEnergy μ ν K L s B₁ B₂ hs hB₁ hB₂ hF₁ hF₂
  obtain ⟨_,_,hI₁⟩ := smoothPatch_signed_smoothing_real_l2 μ volume K s B₁ hs hB₁ hF₁
  obtain ⟨_,_,hI₂⟩ := smoothPatch_signed_smoothing_real_l2 ν volume L s B₂ hs hB₂ hF₂
  let g (R τ : ℝ) := patchRankLawApprox α β f
    (smoothPatchSignedDensity μ K R) (smoothPatchSignedDensity ν L R) R τ
  let Q := (μ.prod ν).map f
  have hgc (R : ℝ) (hR : 1 ≤ R) : ContinuousOn (g R) (Icc ((1:ℝ)/2) 2) := by
    apply Continuous.continuousOn
    exact patchRankLawApprox_continuous α β f hf.continuous.measurable _ _
      (smoothPatch_signed_density_measurable μ K K.continuous R)
      (smoothPatch_signed_density_measurable ν L L.continuous R)
      (hI₁ R (zero_lt_one.trans_le hR)).1 (hI₂ R (zero_lt_one.trans_le hR)).1 R
  have hgcE (R : ℝ) (hR : 1 ≤ R) :
    (∫⁻ τ in Ioc ((1:ℝ)/2) 2, ‖g R τ‖ₑ^2) ≤
      ENNReal.ofReal (D*R^(((n+1:ℕ):ℝ)-2*s)) := by
    have hEq (t : ℝ) : g R t =
      patchSmoothedPair ((volume : Measure E).restrict (closedBall u₀ e))
        ((volume : Measure E).restrict {w | ∀ i : Fin (n+1), w i ∈ Ioc (v₀ i-e) (v₀ i+e)})
        (smoothPatchOscillatoryAmplitude (2*Real.pi*R) φ (patchRankBaseAmplitude α β))
        (smoothPatchSignedDensity μ K R) (smoothPatchSignedDensity ν L R) t := by
      apply patchRankLawApprox_operator α β f hf.continuous.measurable _ _
        (smoothPatch_signed_density_measurable μ K K.continuous R)
        (smoothPatch_signed_density_measurable ν L L.continuous R)
        (hI₁ R (zero_lt_one.trans_le hR)).1 (hI₂ R (zero_lt_one.trans_le hR)).1
      · rw [hαo]
        exact ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith))
      · rw [hβo]
        intro w hw i
        have hh : |w i-v₀ i| ≤ ‖w-v₀‖ := by
          simpa [Real.norm_eq_abs] using (PiLp.norm_apply_le (w-v₀) i)
        have hh' : ‖w-v₀‖ < e/2 := by simpa [dist_eq_norm] using hw
        have hlt := abs_lt.mp (hh.trans_lt hh')
        exact ⟨by linarith [hlt.1],by linarith [hlt.2]⟩
    simp_rw [hEq]
    exact hE R (zero_lt_one.trans_le hR)
  let B := C.toReal * ((μ.real univ * ν.real univ)*2)
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have herr (R : ℝ) (hR : 1 ≤ R) (τ : ℝ) (hτ : τ ∈ Icc ((1:ℝ)/2) 2) :
      ‖spatialMeasureFourier Q (R*τ) - g R τ‖ ≤ B*R^(-(j:ℝ)) := by
    have hτ' : |τ| ≤ 2 := abs_le.mpr ⟨by linarith [hτ.1],hτ.2⟩
    have hh := hError μ ν hμ hν R τ (zero_lt_one.trans_le hR) hτ'
    have heq : spatialMeasureFourier Q (R*τ) =
        ∫ p, Complex.exp (Complex.I*((-2*Real.pi*R*τ*f p : ℝ) : ℂ)) ∂(μ.prod ν) := by
      rw [smoothPatch_distanceLaw_fourier _ _ hf.continuous.measurable]
      apply integral_congr_ae
      filter_upwards [] with p
      congr 1
      push_cast
      ring
    rw [heq]
    have h' := patchRankLaw_enorm_error_real _ C hC ((μ.real univ*ν.real univ)*2) R
      (by positivity) (zero_lt_one.trans_le hR) j hh
    simpa [g,patchRankLawApprox,patchRankLawIntegrand,hα,hβ,α',β',B] using h'
  have hShell := patchRankLaw_shell_lintegral_approx Q g ((n+1:ℕ):ℝ) s (j:ℝ) D B hD hB hjs hgc hgcE herr
  obtain ⟨M,hM,hSupport⟩ := patchRankLaw_compact_support μ ν f hf.continuous u₀ v₀ (e/4) hμ hν
  refine ⟨2*D+3*B^2,by positivity,M,hM,hSupport,hShell,?_⟩
  intro hk hss
  exact smoothPatch_density_of_lintegral_approximation Q g (n+1) s (j:ℝ) D B hk hss
    hD hB hjs hgc hgcE herr

/-- The global argument applies to genuinely local smooth chart phases:
an extension preserves the actual bundled mixed derivatives for every
shell parameter, and shrinking ensures that the original product-law
pushforward is unchanged. -/
theorem smoothPatch_actual_rank_local_phase_law {n : ℕ}
    (f : RankEuclid (n+1) × RankEuclid (n+1) → ℝ)
    (u₀ v₀ : RankEuclid (n+1)) (H : ℝ) (hH : 0 < H)
    (hf : ContDiffOn ℝ ∞ f (ball u₀ H ×ˢ ball v₀ H))
    (hrank : ∀ t : PatchShell, Function.Injective (patchBundledMixed f u₀ v₀ t.1)) :
    ∃ e > 0, e < H ∧ ∀ (μ : Measure (RankEuclid (n+1))) [IsFiniteMeasure μ]
      (ν : Measure (RankEuclid (n+1))) [IsFiniteMeasure ν]
      (s B₁ B₂ : ℝ), 0 ≤ s → 0 ≤ B₁ → 0 ≤ B₂ →
      (∀ x a, 0 < a → μ (closedBall x a) ≤ ENNReal.ofReal (B₁*a^s)) →
      (∀ x a, 0 < a → ν (closedBall x a) ≤ ENNReal.ofReal (B₂*a^s)) →
      (∀ᵐ u ∂μ, u ∈ closedBall u₀ (e/4)) →
      (∀ᵐ v ∂ν, v ∈ closedBall v₀ (e/4)) →
      ∃ D ≥ (0:ℝ), ∃ M ≥ (0:ℝ),
        (∀ᵐ a ∂((μ.prod ν).map f), a ∈ Icc (-M) M) ∧
        (∀ R ≥ 1, (∫⁻ r in Icc (R/2) (2*R),
          ‖spatialMeasureFourier ((μ.prod ν).map f) r‖ₑ^2) ≤
            ENNReal.ofReal (D*R^((n+1:ℕ)+1-(2*s):ℝ))) ∧
        (2 ≤ n+1 → ((n+1:ℕ):ℝ)*2-1 < 2*s →
          ((μ.prod ν).map f) ≪ volume ∧
          volume.withDensity (((μ.prod ν).map f).rnDeriv volume) = ((μ.prod ν).map f)) := by
  obtain ⟨g,hg,_,hEq,hRank⟩ := patchBundledMixed_local_extension f u₀ v₀ (H/4) (H/2) H
    (by positivity) (by linarith) (by linarith) hf
  have hRank' (t : PatchShell) : Function.Injective (patchBundledMixed g u₀ v₀ t.1) := by
    rw [hRank]
    exact hrank t
  obtain ⟨e,he,hLaw⟩ := smoothPatch_actual_rank_local_law g u₀ v₀ hg hRank'
  let e' := min e H / 2
  have he' : 0 < e' := half_pos (lt_min he hH)
  have he'e : e' ≤ e := (half_le_self (lt_min he hH).le).trans (min_le_left _ _)
  have he'H : e' < H := (half_lt_self (lt_min he hH)).trans_le (min_le_right _ _)
  refine ⟨e',he',he'H,?_⟩
  intro μ _ ν _ s B₁ B₂ hs hB₁ hB₂ hF₁ hF₂ hμ hν
  have hμe : ∀ᵐ u ∂μ, u ∈ closedBall u₀ (e/4) :=
    hμ.mono (fun u hu => closedBall_subset_closedBall (by linarith) hu)
  have hνe : ∀ᵐ v ∂ν, v ∈ closedBall v₀ (e/4) :=
    hν.mono (fun v hv => closedBall_subset_closedBall (by linarith) hv)
  have heq : (μ.prod ν).map f = (μ.prod ν).map g := by
    apply Measure.map_congr
    have hmem : ∀ᵐ p ∂(μ.prod ν), p ∈ closedBall u₀ (H/4) ×ˢ closedBall v₀ (H/4) := by
      apply (Measure.ae_prod_mem_iff_ae_ae_mem
        (isClosed_closedBall.measurableSet.prod isClosed_closedBall.measurableSet)).mpr
      filter_upwards [hμ] with u hu
      filter_upwards [hν] with v hv
      exact ⟨closedBall_subset_closedBall (by linarith [he'H]) hu,
        closedBall_subset_closedBall (by linarith [he'H]) hv⟩
    filter_upwards [hmem] with p hp
    exact (hEq p hp).eq_of_nhds.symm
  rw [heq]
  exact hLaw μ ν s B₁ B₂ hs hB₁ hB₂ hF₁ hF₂ hμe hνe

/-- At the strict dimensional threshold the actual local positive law has
an L¹ nonnegative density with translation/Besov modulus and pointwise
Fourier power decay. The original law itself, not a modified approximant,
is the law used by the fixed-band endpoint. -/
theorem smoothPatch_actual_rank_local_besov {n : ℕ}
    (f : RankEuclid (n+1) × RankEuclid (n+1) → ℝ)
    (u₀ v₀ : RankEuclid (n+1)) (H : ℝ) (hH : 0 < H)
    (hf : ContDiffOn ℝ ∞ f (ball u₀ H ×ˢ ball v₀ H))
    (hrank : ∀ t : PatchShell, Function.Injective (patchBundledMixed f u₀ v₀ t.1))
    (hk : 2 ≤ n+1) :
    ∃ e > 0, e < H ∧ ∀ (μ : Measure (RankEuclid (n+1))) [IsFiniteMeasure μ]
      (ν : Measure (RankEuclid (n+1))) [IsFiniteMeasure ν]
      (s B₁ B₂ : ℝ), 0 ≤ s → ((n+1:ℕ):ℝ)*2-1 < 2*s → 0 ≤ B₁ → 0 ≤ B₂ →
      (∀ x a, 0 < a → μ (closedBall x a) ≤ ENNReal.ofReal (B₁*a^s)) →
      (∀ x a, 0 < a → ν (closedBall x a) ≤ ENNReal.ofReal (B₂*a^s)) →
      (∀ᵐ u ∂μ, u ∈ closedBall u₀ (e/4)) →
      (∀ᵐ v ∂ν, v ∈ closedBall v₀ (e/4)) →
      ∃ θ : ℝ, 0 < θ ∧ θ < 1 ∧
        ∃ ρ : ℝ → ℝ, Measurable ρ ∧ Integrable ρ ∧ (∀ x, 0 ≤ ρ x) ∧
          (μ.prod ν).map f = volume.withDensity (fun x => ENNReal.ofReal (ρ x)) ∧
          ∃ D C : ℝ, 0 ≤ D ∧ 0 ≤ C ∧
            (∀ h : ℝ, (∫ x, |ρ (x+h)-ρ x|) ≤ D*|h|^θ) ∧
            (∀ r : ℝ, ‖spatialMeasureFourier ((μ.prod ν).map f) r‖ ≤ C*(1+|r|)^(-θ)) := by
  obtain ⟨e,he,heH,hLaw⟩ := smoothPatch_actual_rank_local_phase_law f u₀ v₀ H hH hf hrank
  refine ⟨e,he,heH,?_⟩
  intro μ _ ν _ s B₁ B₂ hs hss hB₁ hB₂ hF₁ hF₂ hμ hν
  obtain ⟨D,hD,M,hM,hSupport,hShell,_⟩ := hLaw μ ν s B₁ B₂ hs hB₁ hB₂ hF₁ hF₂ hμ hν
  let γ := 2*s - ((n+1:ℕ):ℝ) - 1
  have hk' : (2:ℝ) ≤ ((n+1:ℕ):ℝ) := by exact_mod_cast hk
  have hγ : 0 < γ := by dsimp [γ]; linarith
  apply patchBand_besov_of_positive_shell ((μ.prod ν).map f) (-M) M D γ hD hγ hSupport
  intro j
  let R := (2:ℝ)^(j+1)
  have hR : 1 ≤ R := one_le_pow₀ (by norm_num)
  have h := hShell R hR
  have hconv (z : ℂ) : ENNReal.ofReal (‖z‖^2) = ‖z‖ₑ^2 := by
    rw [ENNReal.ofReal_pow (norm_nonneg _) 2,ofReal_norm_eq_enorm]
  simp_rw [hconv]
  rw [show -γ = ((n+1:ℕ):ℝ)+1-2*s by dsimp [γ]; ring]
  exact h

end
end Falconer
