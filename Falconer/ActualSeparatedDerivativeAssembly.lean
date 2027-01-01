import Falconer.ActualShellFiniteAssembly
import Falconer.ActualWeightedFourierEnergy
import Falconer.ActualEmbeddedShellPairing

/-! Once the actual angular differential products are normalized by
their own derivative scales, each radial multiplier has norm at most
one. Recombine the finite derivative list using one frequency measure
and one independent-angle energy bound. -/
open Set MeasureTheory
open scoped ENNReal BigOperators ContDiff
namespace Falconer
noncomputable section

variable {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  [FiniteDimensional ℝ W] [MeasurableSpace W] [BorelSpace W]
  {R Ω X Y ι : Type*} [MeasurableSpace R] [MeasurableSpace Ω]
  [MeasurableSpace X] [MeasurableSpace Y]

theorem actualSeparated_derivative_energy_assembly
    (ρ : Measure R) [SFinite ρ] (σ : Measure Ω) [SFinite σ]
    (μ : Measure X) [SFinite μ] (ν : Measure Y) [SFinite ν]
    (e : X → W) (g : Y → W) (he : Measurable e) (hg : Measurable g)
    (s : Finset ι) (A : ι → (R × Ω) × X → ℂ) (B : ι → (R × Ω) × Y → ℂ)
    (hA : ∀ i ∈ s, Measurable (A i)) (hB : ∀ i ∈ s, Measurable (B i))
    (q : ι → Ω × W → ℂ) (hq : ∀ i ∈ s, Measurable (q i))
    (Q : ℝ≥0∞) (hQ : Q ≠ ∞) (hqB : ∀ i ∈ s, ∀ p, ‖q i p‖ₑ ≤ Q)
    (C : ℝ≥0∞)
    (hC : ∀ i ∈ s, ∀ ξ : W, (∫⁻ r, ∫⁻ p : Ω × Ω,
      ‖modulatedEmbeddedEndpoint μ e (A i) r ξ p.1‖ₑ^2 *
      ‖modulatedEmbeddedEndpoint ν g (B i) r (-ξ) p.2‖ₑ^2 ∂σ.prod σ ∂ρ) ≤ C)
    (c : ι → R → ℂ) (hc : ∀ i ∈ s, Measurable (c i))
    (hcb : ∀ i ∈ s, ∀ r, ‖c i r‖ₑ ≤ 1)
    (F E : R → ℂ) (hE : Measurable E)
    (err : ℝ≥0∞) (herr : (∫⁻ r, ‖E r‖ₑ^2 ∂ρ) ≤ err)
    (heq : ∀ r, F r =
      (∑ i ∈ s, c i r * ∫ ξ : W, ∫ θ, q i (θ,ξ) *
        modulatedEmbeddedEndpoint μ e (A i) r ξ θ *
        star (modulatedEmbeddedEndpoint ν g (B i) r (-ξ) θ) ∂σ ∂separationMeasure) + E r) :
    (∫⁻ r, ‖F r‖ₑ^2 ∂ρ) ≤
      2*((s.card : ℝ≥0∞)^2*((separationMeasure (V := W) univ)^2*(Q^2*C))+err) := by
  let U (i : ι) := modulatedEmbeddedEndpoint μ e (A i)
  let V (i : ι) := fun r ξ θ => modulatedEmbeddedEndpoint ν g (B i) r (-ξ) θ
  let J (i : ι) (r : R) := ∫ ξ : W, ∫ θ, q i (θ,ξ)*U i r ξ θ*star (V i r ξ θ) ∂σ ∂separationMeasure
  let T (i : ι) (r : R) := c i r * J i r
  have hJ (i : ι) (hi : i ∈ s) : Measurable (J i) := by
    have hU := measurable_modulatedEmbeddedEndpoint μ e he (A i) (hA i hi)
    have hV : Measurable (fun p : (R × W) × Ω => V i p.1.1 p.1.2 p.2) :=
      (measurable_modulatedEmbeddedEndpoint ν g hg (B i) (hB i hi)).comp
        ((measurable_fst.fst.prodMk measurable_fst.snd.neg).prodMk measurable_snd)
    have hq' : Measurable (fun p : (R × W) × Ω => q i (p.2,p.1.2)) :=
      (hq i hi).comp (measurable_snd.prodMk measurable_fst.snd)
    have hinner := measurable_common_angle_kernel σ _ _ _ hq' hU hV
    exact hinner.stronglyMeasurable.integral_prod_right'.measurable
  refine shell_finite_energy_assembly ρ s F E T
    (fun i hi => (hc i hi).mul (hJ i hi)) hE heq _ err ?_ herr
  intro i hi
  have H := actualEmbedded_fourier_energy_bound ρ σ μ ν e g he hg
    (A i) (B i) (hA i hi) (hB i hi) (q i) (hq i hi) Q hQ
    (hqB i hi) C (hC i hi)
  refine (lintegral_mono (fun r => ?_)).trans H
  change ‖c i r*J i r‖ₑ^2 ≤ ‖J i r‖ₑ^2
  rw [enorm_mul,mul_pow]
  exact (mul_le_mul_right' (pow_le_pow_left' (hcb i hi r) 2) _).trans_eq (by rw [one_pow,one_mul])

/-- Separated derivative energy of the original spatial pair integral.
Here the geometric factors are the actual compact smooth coefficients,
and the two jointly measurable endpoint profiles need not be smooth
spatially. The upper bound is the energy of the actual modulated
derivative list. -/
theorem actualCompact_derivative_pair_energy
    (ρ : Measure R) [SFinite ρ] (σ : Measure Ω) [IsFiniteMeasure σ]
    (μ : Measure X) [IsFiniteMeasure μ] (ν : Measure Y) [IsFiniteMeasure ν]
    (e : X → W) (g : Y → W) (he : Measurable e) (hg : Measurable g)
    (s : Finset ι) (A : ι → (R × Ω) × X → ℂ) (B : ι → (R × Ω) × Y → ℂ)
    (hA : ∀ i ∈ s, Measurable (A i)) (hB : ∀ i ∈ s, Measurable (B i))
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hAb : ∀ i ∈ s, ∀ p, ‖A i p‖ ≤ a) (hBb : ∀ i ∈ s, ∀ p, ‖B i p‖ ≤ b)
    (f : ι → Ω → W → ℂ) (hf : ∀ i ∈ s, ∀ θ, ContDiff ℝ ∞ (f i θ))
    (hfc : ∀ i ∈ s, ∀ θ, HasCompactSupport (f i θ))
    (hq : ∀ i ∈ s, Measurable (fun p : Ω × W => separatedCoefficient (f i p.1) p.2))
    {Q : ℝ} (hQ : 0 ≤ Q) (hqB : ∀ i ∈ s, ∀ p : Ω × W, ‖separatedCoefficient (f i p.1) p.2‖ ≤ Q)
    (C : ℝ≥0∞)
    (hC : ∀ i ∈ s, ∀ ξ : W, (∫⁻ r, ∫⁻ p : Ω × Ω,
      ‖modulatedEmbeddedEndpoint μ e (A i) r ξ p.1‖ₑ^2 *
      ‖modulatedEmbeddedEndpoint ν g (B i) r (-ξ) p.2‖ₑ^2 ∂σ.prod σ ∂ρ) ≤ C)
    (c : ι → R → ℂ) (hc : ∀ i ∈ s, Measurable (c i))
    (hcb : ∀ i ∈ s, ∀ r, ‖c i r‖ₑ ≤ 1) :
    let M := fun r => ∑ i ∈ s, c i r *
      ∫ θ, ∫ z : X × Y, f i θ (e z.1+g z.2)*A i ((r,θ),z.1)*
        star (B i ((r,θ),z.2)) ∂μ.prod ν ∂σ
    (∫⁻ r, ‖M r‖ₑ^2 ∂ρ) ≤
      2*((s.card : ℝ≥0∞)^2*((separationMeasure (V := W) univ)^2*((ENNReal.ofReal Q)^2*C))) := by
  let M := fun r => ∑ i ∈ s, c i r *
      ∫ θ, ∫ z : X × Y, f i θ (e z.1+g z.2)*A i ((r,θ),z.1)*
        star (B i ((r,θ),z.2)) ∂μ.prod ν ∂σ
  have hpair (i : ι) (hi : i ∈ s) (r : R) :
      (∫ θ, ∫ z : X × Y, f i θ (e z.1+g z.2)*A i ((r,θ),z.1)*
        star (B i ((r,θ),z.2)) ∂μ.prod ν ∂σ) =
      ∫ ξ : W, ∫ θ, separatedCoefficient (f i θ) ξ *
        modulatedEmbeddedEndpoint μ e (A i) r ξ θ *
        star (modulatedEmbeddedEndpoint ν g (B i) r (-ξ) θ) ∂σ ∂separationMeasure := by
    let Ar : Ω × X → ℂ := fun p => A i ((r,p.1),p.2)
    let Br : Ω × Y → ℂ := fun p => star (B i ((r,p.1),p.2))
    have hAr : Measurable Ar := (hA i hi).comp
      ((measurable_const.prodMk measurable_fst).prodMk measurable_snd)
    have hBr : Measurable Br := Complex.continuous_conj.measurable.comp ((hB i hi).comp
      ((measurable_const.prodMk measurable_fst).prodMk measurable_snd))
    have H := compact_embedded_angular_pairing σ (f i) (hf i hi) (hfc i hi)
      μ ν e g he hg Ar Br hAr hBr (hq i hi) ha hb hQ
      (fun p => hAb i hi _) (fun p => by simpa [Br,norm_star] using hBb i hi ((r,p.1),p.2))
      (hqB i hi)
    change _ = _ at H
    rw [H]
    apply integral_congr_ae
    filter_upwards [] with ξ
    apply integral_congr_ae
    filter_upwards [] with θ
    unfold modulatedEmbeddedEndpoint
    dsimp [Ar,Br]
    congr 1
    symm
    change (starRingEnd ℂ) _ = _
    rw [← integral_conj]
    apply integral_congr_ae
    filter_upwards [] with y
    rw [map_mul]
    change star (endpointChar (-ξ) (g y)) * star (B i ((r,θ),y)) = _
    rw [conj_endpointChar_neg]
    rfl
  have heq : ∀ r, M r =
      (∑ i ∈ s, c i r * ∫ ξ : W, ∫ θ, separatedCoefficient (f i θ) ξ *
        modulatedEmbeddedEndpoint μ e (A i) r ξ θ *
        star (modulatedEmbeddedEndpoint ν g (B i) r (-ξ) θ) ∂σ ∂separationMeasure) + 0 := by
    intro r
    simp only [M,add_zero]
    apply Finset.sum_congr rfl
    intro i hi
    rw [hpair i hi r]
  have H := actualSeparated_derivative_energy_assembly ρ σ μ ν e g he hg s A B hA hB
    (fun i p => separatedCoefficient (f i p.1) p.2) hq (ENNReal.ofReal Q)
    ENNReal.ofReal_ne_top
    (fun i hi p => by rw [← ofReal_norm_eq_enorm]; exact ENNReal.ofReal_le_ofReal (hqB i hi p))
    C hC c hc hcb M (fun _ => 0) measurable_const 0 (by simp) heq
  simpa only [add_zero] using H

end
end Falconer
