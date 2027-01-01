import Falconer.ConjugatedFourierPair
import Falconer.SeparatedAngularL2

/-! The actual separated spatial pairing has radial squared energy bounded by
the independent-angle endpoint energy. The coefficient is smooth in space;
the endpoint profiles are merely bounded and measurable. -/

open MeasureTheory
open scoped ENNReal SchwartzMap RealInnerProductSpace

namespace Falconer
set_option maxHeartbeats 350000

variable {W R Ω : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  [FiniteDimensional ℝ W] [MeasurableSpace W] [BorelSpace W]
  [MeasurableSpace R] [MeasurableSpace Ω]

noncomputable def modulatedEndpoint (μ : Measure W) (A : (R × Ω) × W → ℂ)
    (r : R) (ξ : W) (ω : Ω) : ℂ :=
  ∫ x, endpointChar ξ x * A ((r,ω),x) ∂μ

theorem measurable_modulatedEndpoint (μ : Measure W) [SFinite μ]
    (A : (R × Ω) × W → ℂ) (hA : Measurable A) :
    Measurable (fun p : (R × W) × Ω => modulatedEndpoint μ A p.1.1 p.1.2 p.2) := by
  have hc : Continuous (Function.uncurry (endpointChar : W → W → ℂ)) := by
    unfold Function.uncurry endpointChar
    fun_prop
  have h : Measurable (fun p : ((R × W) × Ω) × W =>
      endpointChar p.1.1.2 p.2 * A ((p.1.1.1,p.1.2),p.2)) :=
    (hc.measurable.comp (measurable_fst.fst.snd.prodMk measurable_snd)).mul
      (hA.comp ((measurable_fst.fst.fst.prodMk measurable_fst.snd).prodMk measurable_snd))
  exact h.stronglyMeasurable.integral_prod_right'.measurable

/-- Exact independent-angle product-energy identity for each radial
parameter and frequency. No angular differentiability of a mask is used. -/
theorem independent_angle_endpoint_energy (σ : Measure Ω) [SFinite σ]
    (U V : Ω → ℂ) (hU : Measurable U) (hV : Measurable V) :
    (∫⁻ p : Ω × Ω, ‖U p.1‖ₑ ^ 2 * ‖V p.2‖ₑ ^ 2 ∂σ.prod σ) =
      (∫⁻ ω, ‖U ω‖ₑ ^ 2 ∂σ) * (∫⁻ ω, ‖V ω‖ₑ ^ 2 ∂σ) := by
  exact lintegral_prod_mul (hU.enorm.pow_const 2).aemeasurable
    (hV.enorm.pow_const 2).aemeasurable

/-- Endpoint sample spaces need not themselves be the Fourier carrier.
Only their coordinate embeddings appear in the modulation. -/
@[irreducible] noncomputable def modulatedEmbeddedEndpoint {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (e : X → W) (A : (R × Ω) × X → ℂ) (r : R) (ξ : W)
    (ω : Ω) : ℂ := ∫ x, endpointChar ξ (e x) * A ((r,ω),x) ∂μ

theorem measurable_modulatedEmbeddedEndpoint {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [SFinite μ] (e : X → W) (he : Measurable e)
    (A : (R × Ω) × X → ℂ) (hA : Measurable A) :
    Measurable (fun p : (R × W) × Ω => modulatedEmbeddedEndpoint μ e A p.1.1 p.1.2 p.2) := by
  have hc : Continuous (Function.uncurry (endpointChar : W → W → ℂ)) := by
    unfold Function.uncurry endpointChar
    fun_prop
  have h : Measurable (fun p : ((R × W) × Ω) × X =>
      endpointChar p.1.1.2 (e p.2) * A ((p.1.1.1,p.1.2),p.2)) :=
    (hc.measurable.comp (measurable_fst.fst.snd.prodMk (he.comp measurable_snd))).mul
      (hA.comp ((measurable_fst.fst.fst.prodMk measurable_fst.snd).prodMk measurable_snd))
  unfold modulatedEmbeddedEndpoint
  exact h.stronglyMeasurable.integral_prod_right'.measurable

/-- Actual continuous Fourier-carrier energy bound for independent endpoint
sample spaces and coordinate embeddings. Each endpoint must use its own
modulated profile in the independent-angle hypothesis. -/
theorem actualEmbedded_fourier_energy_bound
    {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (ρ : Measure R) [SFinite ρ] (σ : Measure Ω) [SFinite σ]
    (μ : Measure X) [SFinite μ] (ν : Measure Y) [SFinite ν]
    (e : X → W) (g : Y → W) (he : Measurable e) (hg : Measurable g)
    (A : (R × Ω) × X → ℂ) (B : (R × Ω) × Y → ℂ)
    (hA : Measurable A) (hB : Measurable B)
    (q : Ω × W → ℂ) (hq : Measurable q)
    (Q : ℝ≥0∞) (hQ : Q ≠ ∞) (hqB : ∀ p, ‖q p‖ₑ ≤ Q)
    (C : ℝ≥0∞)
    (hC : ∀ ξ : W, (∫⁻ r, ∫⁻ p : Ω × Ω,
      ‖modulatedEmbeddedEndpoint μ e A r ξ p.1‖ₑ ^ 2 *
      ‖modulatedEmbeddedEndpoint ν g B r (-ξ) p.2‖ₑ ^ 2 ∂σ.prod σ ∂ρ) ≤ C) :
    (∫⁻ r, ‖∫ ξ : W, ∫ ω, q (ω,ξ) *
      modulatedEmbeddedEndpoint μ e A r ξ ω *
      star (modulatedEmbeddedEndpoint ν g B r (-ξ) ω) ∂σ ∂separationMeasure‖ₑ ^ 2 ∂ρ) ≤
      (separationMeasure (V := W) Set.univ)^2 * (Q^2*C) := by
  let U := modulatedEmbeddedEndpoint μ e A
  let V := fun r ξ ω => modulatedEmbeddedEndpoint ν g B r (-ξ) ω
  have hmU : Measurable (fun p : (R × W) × Ω => U p.1.1 p.1.2 p.2) :=
    measurable_modulatedEmbeddedEndpoint μ e he A hA
  have hmV : Measurable (fun p : (R × W) × Ω => V p.1.1 p.1.2 p.2) :=
    (measurable_modulatedEmbeddedEndpoint ν g hg B hB).comp
      (show Measurable (fun p : (R × W) × Ω => ((p.1.1,-p.1.2),p.2)) from
      (measurable_fst.fst.prodMk measurable_fst.snd.neg).prodMk measurable_snd)
  have hum (r : R) (ξ : W) : Measurable (U r ξ) := by
    exact hmU.comp (show Measurable (fun ω : Ω => ((r,ξ),ω)) from measurable_const.prodMk measurable_id)
  have hvm (r : R) (ξ : W) : Measurable (V r ξ) := by
    exact hmV.comp (show Measurable (fun ω : Ω => ((r,ξ),ω)) from measurable_const.prodMk measurable_id)
  have hCb (ξ : W) : (∫⁻ r, (∫⁻ ω, ‖U r ξ ω‖ₑ ^ 2 ∂σ) *
      (∫⁻ ω, ‖V r ξ ω‖ₑ ^ 2 ∂σ) ∂ρ) ≤ C := by
    refine le_trans ?_ (hC ξ)
    apply le_of_eq
    apply lintegral_congr
    intro r
    exact (independent_angle_endpoint_energy σ _ _ (hum r ξ) (hvm r ξ)).symm
  have hqm : Measurable (fun p : (R × W) × Ω => q (p.2,p.1.2)) :=
    hq.comp (measurable_snd.prodMk measurable_fst.snd)
  have hT := measurable_common_angle_kernel σ (fun p : (R × W) × Ω => q (p.2,p.1.2))
    (fun p => U p.1.1 p.1.2 p.2) (fun p => V p.1.1 p.1.2 p.2) hqm hmU hmV
  change (∫⁻ r, ‖∫ ξ : W, ∫ ω, q (ω,ξ) * U r ξ ω * star (V r ξ ω) ∂σ ∂separationMeasure‖ₑ ^ 2 ∂ρ) ≤ _
  exact separated_common_angle_shell_bound ρ separationMeasure σ (fun ξ ω => q (ω,ξ))
    U V hum hvm Q hQ (fun ξ ω => hqB (ω,ξ)) hT C hCb

/-- Bounded measurable sampled symbols make each modulated endpoint
integral genuinely integrable, rather than relying on the convention
for nonintegrable functions. -/
theorem integrable_modulatedEmbeddedEndpoint {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] (e : X → W) (he : Measurable e)
    (A : (R × Ω) × X → ℂ) (hA : Measurable A) {a : ℝ}
    (ha : ∀ p, ‖A p‖ ≤ a) (r : R) (ξ : W) (ω : Ω) :
    Integrable (fun x => endpointChar ξ (e x) * A ((r,ω),x)) μ := by
  have hc : Continuous (Function.uncurry (endpointChar : W → W → ℂ)) := by
    unfold Function.uncurry endpointChar
    fun_prop
  have hm : Measurable (fun x => endpointChar ξ (e x) * A ((r,ω),x)) :=
    (hc.measurable.comp (measurable_const.prodMk he)).mul
      (hA.comp (measurable_const.prodMk measurable_id))
  apply (integrable_const a).mono' hm.aestronglyMeasurable
  filter_upwards [] with x
  simpa only [norm_mul, norm_endpointChar, one_mul] using ha ((r,ω),x)

/-- Genuine joint integrability of the separated kernel at fixed radial
parameter for finite endpoint and angular measures. The bounded
coefficient and symbol masks ensure all Fubini steps apply. -/
theorem integrable_embedded_frequency_angle
    {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (σ : Measure Ω) [IsFiniteMeasure σ]
    (μ : Measure X) [IsFiniteMeasure μ] (ν : Measure Y) [IsFiniteMeasure ν]
    (e : X → W) (g : Y → W) (he : Measurable e) (hg : Measurable g)
    (A : (R × Ω) × X → ℂ) (B : (R × Ω) × Y → ℂ)
    (hA : Measurable A) (hB : Measurable B)
    (q : Ω × W → ℂ) (hq : Measurable q)
    {Q a b : ℝ} (hQ : 0 ≤ Q) (ha : 0 ≤ a)
    (hqB : ∀ p, ‖q p‖ ≤ Q) (hAb : ∀ p, ‖A p‖ ≤ a) (hBb : ∀ p, ‖B p‖ ≤ b)
    (r : R) :
    Integrable (fun p : Ω × W => q p * modulatedEmbeddedEndpoint μ e A r p.2 p.1 *
      star (modulatedEmbeddedEndpoint ν g B r (-p.2) p.1)) (σ.prod separationMeasure) := by
  let U (p : Ω × W) := modulatedEmbeddedEndpoint μ e A r p.2 p.1
  let V (p : Ω × W) := modulatedEmbeddedEndpoint ν g B r (-p.2) p.1
  have hmU : Measurable U := (measurable_modulatedEmbeddedEndpoint μ e he A hA).comp
    (show Measurable (fun p : Ω × W => ((r,p.2),p.1)) from
      (measurable_const.prodMk measurable_snd).prodMk measurable_fst)
  have hmV : Measurable V := (measurable_modulatedEmbeddedEndpoint ν g hg B hB).comp
    (show Measurable (fun p : Ω × W => ((r,-p.2),p.1)) from
      (measurable_const.prodMk measurable_snd.neg).prodMk measurable_fst)
  have hm : Measurable (fun p => q p * U p * star (V p)) :=
    (hq.mul hmU).mul (Complex.continuous_conj.measurable.comp hmV)
  apply (integrable_const (Q * (μ.real Set.univ * a) * (ν.real Set.univ * b))).mono'
    hm.aestronglyMeasurable
  filter_upwards [] with p
  change ‖q p * U p * star (V p)‖ ≤ _
  rw [norm_mul, norm_mul, norm_star]
  have hu : ‖U p‖ ≤ μ.real Set.univ * a := by
    rw [mul_comm]
    unfold U modulatedEmbeddedEndpoint
    exact norm_integral_le_of_norm_le_const (μ := μ) (C := a)
      (f := fun x => endpointChar p.2 (e x) * A ((r,p.1),x))
      (Filter.Eventually.of_forall fun x => by
        simpa only [norm_mul, norm_endpointChar, one_mul] using hAb ((r,p.1),x))
  have hv : ‖V p‖ ≤ ν.real Set.univ * b := by
    rw [mul_comm]
    unfold V modulatedEmbeddedEndpoint
    exact norm_integral_le_of_norm_le_const (μ := ν) (C := b)
      (f := fun y => endpointChar (-p.2) (g y) * B ((r,p.1),y))
      (Filter.Eventually.of_forall fun y => by
        simpa only [norm_mul, norm_endpointChar, one_mul] using hBb ((r,p.1),y))
  exact mul_le_mul (mul_le_mul (hqB p) hu (norm_nonneg _) hQ)
    hv (norm_nonneg _) (mul_nonneg hQ (mul_nonneg ENNReal.toReal_nonneg ha))

/-- Rewriting a raw complex y-symbol as a conjugate of a transform
requires conjugating the original symbol *and* the negative-frequency
character. This exact identity is valid even for nonreal y-profiles. -/
theorem star_modulatedEmbeddedEndpoint_neg
    {X : Type*} [MeasurableSpace X] (μ : Measure X) (e : X → W)
    (B : (R × Ω) × X → ℂ) (r : R) (ξ : W) (ω : Ω) :
    star (modulatedEmbeddedEndpoint μ e (fun p => star (B p)) r (-ξ) ω) =
      modulatedEmbeddedEndpoint μ e B r ξ ω := by
  unfold modulatedEmbeddedEndpoint
  change (starRingEnd ℂ) (∫ x, endpointChar (-ξ) (e x) * star (B ((r,ω),x)) ∂μ) = _
  rw [← integral_conj]
  apply integral_congr_ae
  filter_upwards [] with x
  rw [map_mul]
  change star (endpointChar (-ξ) (e x)) * star (star (B ((r,ω),x))) = _
  rw [conj_endpointChar_neg,star_star]

end Falconer
