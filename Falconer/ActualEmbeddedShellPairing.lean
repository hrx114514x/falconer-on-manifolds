import Falconer.ActualSpatialFourierBudget
import Falconer.JointFourierCoefficient
import Mathlib.MeasureTheory.Integral.Prod

/-! Exact spatial separation for independently measured endpoints,
with arbitrary measurable coordinate embeddings. No derivative of
either endpoint factor enters the representation. -/
open Set MeasureTheory
open scoped ENNReal FourierTransform ContDiff SchwartzMap BigOperators
namespace Falconer
noncomputable section

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
  {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

theorem continuous_uncurry_endpointChar :
    Continuous (Function.uncurry (endpointChar : V → V → ℂ)) := by
  unfold Function.uncurry endpointChar
  fun_prop

/-- The actual weighted Fourier inversion is applied at the sum of
two embedded endpoint coordinates. Integration is over the original
finite measures, not inverses of coordinate embeddings. -/
theorem compact_separate_embedded_pairing (f : V → ℂ)
    (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f)
    (μ : Measure X) (ν : Measure Y) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (u : X → V) (v : Y → V) (hu : Measurable u) (hv : Measurable v)
    (A : X → ℂ) (B : Y → ℂ) (hA : Measurable A) (hB : Measurable B)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hAb : ∀ x, ‖A x‖ ≤ a) (hBb : ∀ y, ‖B y‖ ≤ b) :
    (∫ z : X × Y, f (u z.1 + v z.2) * A z.1 * B z.2 ∂μ.prod ν) =
      ∫ ξ : V, separatedCoefficient f ξ *
        (∫ x, endpointChar ξ (u x) * A x ∂μ) *
        (∫ y, endpointChar ξ (v y) * B y ∂ν) ∂separationMeasure := by
  let J (z : X × Y) (ξ : V) :=
    separatedCoefficient f ξ * (endpointChar ξ (u z.1) * A z.1) *
      (endpointChar ξ (v z.2) * B z.2)
  let l := Module.finrank ℝ V + 1
  let K := 2 ^ l * ((∫ x : V, ‖f x‖) + 2 ^ l *
    ∑ j ∈ Finset.range (l+1), ∫ x : V, ‖iteratedFDeriv ℝ j f x‖)
  have hK (ξ : V) : ‖separatedCoefficient f ξ‖ ≤ K :=
    norm_separatedCoefficient_compact_le f hf hfc ξ
  have hK0 : 0 ≤ K := (norm_nonneg (separatedCoefficient f 0)).trans (hK 0)
  let F := compactSchwartzAmplitude f hf hfc
  have hc : Continuous (separatedCoefficient f) := by
    change Continuous (separatedCoefficient (F : V → ℂ))
    apply (SchwartzMap.fourierTransformCLM ℂ F).continuous.div
      (Complex.continuous_ofReal.comp continuous_separationWeight)
    exact fun ξ => Complex.ofReal_ne_zero.mpr (separationWeight_pos ξ).ne'
  have hJ : Measurable (Function.uncurry J) := by
    dsimp [Function.uncurry,J]
    exact ((hc.measurable.comp measurable_snd).mul
      ((continuous_uncurry_endpointChar.measurable.comp
        (measurable_snd.prodMk (hu.comp measurable_fst.fst))).mul
        (hA.comp measurable_fst.fst))).mul
      ((continuous_uncurry_endpointChar.measurable.comp
        (measurable_snd.prodMk (hv.comp measurable_fst.snd))).mul
        (hB.comp measurable_fst.snd))
  have hI : Integrable (Function.uncurry J) ((μ.prod ν).prod (separationMeasure : Measure V)) := by
    apply (integrable_const (K*a*b)).mono' hJ.aestronglyMeasurable
    filter_upwards [] with p
    simp only [Function.uncurry,J,norm_mul,norm_endpointChar,one_mul]
    gcongr
    · exact hK _
    · exact hAb _
    · exact hBb _
  calc
    _ = ∫ z : X × Y, ∫ ξ : V, J z ξ ∂separationMeasure ∂μ.prod ν := by
      apply integral_congr_ae
      filter_upwards [] with z
      rw [compact_separated_weighted_inversion f hf hfc (u z.1) (v z.2),
        ← integral_mul_const,← integral_mul_const]
      apply integral_congr_ae
      filter_upwards [] with ξ
      dsimp [J]
      ring
    _ = ∫ ξ : V, ∫ z : X × Y, J z ξ ∂μ.prod ν ∂separationMeasure :=
      integral_integral_swap hI
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [] with ξ
      have h (z : X × Y) : J z ξ = separatedCoefficient f ξ *
          ((endpointChar ξ (u z.1)*A z.1)*(endpointChar ξ (v z.2)*B z.2)) := by
        simp only [J,mul_assoc]
      simp_rw [h]
      rw [integral_const_mul,integral_prod_mul (μ := μ) (ν := ν)
        (fun x => endpointChar ξ (u x)*A x) (fun y => endpointChar ξ (v y)*B y),mul_assoc]

/-- Exact angular/frequency swap for the actual jointly measurable
modulated endpoint transforms. This is the kernel used before the
weighted independent-angle L² estimate. -/
theorem embedded_pairing_angular_swap
    {Ω : Type*} [MeasurableSpace Ω] (σ : Measure Ω) [IsFiniteMeasure σ]
    (μ : Measure X) (ν : Measure Y) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (u : X → V) (v : Y → V) (hu : Measurable u) (hv : Measurable v)
    (A : Ω × X → ℂ) (B : Ω × Y → ℂ)
    (hA : Measurable A) (hB : Measurable B)
    (q : Ω × V → ℂ) (hq : Measurable q)
    {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hAb : ∀ z, ‖A z‖ ≤ a) (hBb : ∀ z, ‖B z‖ ≤ b) (hqb : ∀ z, ‖q z‖ ≤ c) :
    (∫ θ, ∫ ξ : V, q (θ,ξ) *
      (∫ x, endpointChar ξ (u x)*A (θ,x) ∂μ) *
      (∫ y, endpointChar ξ (v y)*B (θ,y) ∂ν) ∂separationMeasure ∂σ) =
    ∫ ξ : V, ∫ θ, q (θ,ξ) *
      (∫ x, endpointChar ξ (u x)*A (θ,x) ∂μ) *
      (∫ y, endpointChar ξ (v y)*B (θ,y) ∂ν) ∂σ ∂separationMeasure := by
  let U (p : Ω × V) := ∫ x, endpointChar p.2 (u x)*A (p.1,x) ∂μ
  let V' (p : Ω × V) := ∫ y, endpointChar p.2 (v y)*B (p.1,y) ∂ν
  have hU' : Measurable (fun p : (Ω × V) × X =>
      endpointChar p.1.2 (u p.2)*A (p.1.1,p.2)) :=
    (continuous_uncurry_endpointChar.measurable.comp
      (measurable_fst.snd.prodMk (hu.comp measurable_snd))).mul
      (hA.comp (measurable_fst.fst.prodMk measurable_snd))
  have hU : Measurable U := (hU'.stronglyMeasurable.integral_prod_right' (ν := μ)).measurable
  have hV' : Measurable (fun p : (Ω × V) × Y =>
      endpointChar p.1.2 (v p.2)*B (p.1.1,p.2)) :=
    (continuous_uncurry_endpointChar.measurable.comp
      (measurable_fst.snd.prodMk (hv.comp measurable_snd))).mul
      (hB.comp (measurable_fst.fst.prodMk measurable_snd))
  have hV : Measurable V' := (hV'.stronglyMeasurable.integral_prod_right' (ν := ν)).measurable
  have hUb (p : Ω × V) : ‖U p‖ ≤ a * μ.real univ := by
    apply norm_integral_le_of_norm_le_const
    filter_upwards [] with x
    simp only [norm_mul,norm_endpointChar,one_mul]
    exact hAb _
  have hVb (p : Ω × V) : ‖V' p‖ ≤ b * ν.real univ := by
    apply norm_integral_le_of_norm_le_const
    filter_upwards [] with y
    simp only [norm_mul,norm_endpointChar,one_mul]
    exact hBb _
  have hI : Integrable (fun p : Ω × V => q p * U p * V' p)
      (σ.prod (separationMeasure : Measure V)) := by
    apply (integrable_const (c*(a*μ.real univ)*(b*ν.real univ))).mono'
      ((hq.mul hU).mul hV).aestronglyMeasurable
    filter_upwards [] with p
    simp only [norm_mul]
    gcongr
    · exact hqb p
    · exact hUb p
    · exact hVb p
  exact integral_integral_swap hI

/-- Complete exact separation and swap on the angular family of
actual compact smooth geometric coefficients. Bounded measurable
endpoint profiles stay outside all spatial differentiation. -/
theorem compact_embedded_angular_pairing
    {Ω : Type*} [MeasurableSpace Ω] (σ : Measure Ω) [IsFiniteMeasure σ]
    (f : Ω → V → ℂ) (hf : ∀ θ, ContDiff ℝ ∞ (f θ))
    (hfc : ∀ θ, HasCompactSupport (f θ))
    (μ : Measure X) (ν : Measure Y) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (u : X → V) (v : Y → V) (hu : Measurable u) (hv : Measurable v)
    (A : Ω × X → ℂ) (B : Ω × Y → ℂ)
    (hA : Measurable A) (hB : Measurable B)
    (hq : Measurable (fun p : Ω × V => separatedCoefficient (f p.1) p.2))
    {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hAb : ∀ z, ‖A z‖ ≤ a) (hBb : ∀ z, ‖B z‖ ≤ b)
    (hqb : ∀ z : Ω × V, ‖separatedCoefficient (f z.1) z.2‖ ≤ c) :
    (∫ θ, ∫ z : X × Y, f θ (u z.1 + v z.2)*A (θ,z.1)*B (θ,z.2) ∂μ.prod ν ∂σ) =
    ∫ ξ : V, ∫ θ, separatedCoefficient (f θ) ξ *
      (∫ x, endpointChar ξ (u x)*A (θ,x) ∂μ) *
      (∫ y, endpointChar ξ (v y)*B (θ,y) ∂ν) ∂σ ∂separationMeasure := by
  rw [show (fun θ => ∫ z : X × Y, f θ (u z.1+v z.2)*A (θ,z.1)*B (θ,z.2) ∂μ.prod ν) =
      fun θ => ∫ ξ : V, separatedCoefficient (f θ) ξ *
        (∫ x, endpointChar ξ (u x)*A (θ,x) ∂μ) *
        (∫ y, endpointChar ξ (v y)*B (θ,y) ∂ν) ∂separationMeasure by
    funext θ
    exact compact_separate_embedded_pairing (f θ) (hf θ) (hfc θ) μ ν u v hu hv
      (fun x => A (θ,x)) (fun y => B (θ,y))
      (hA.comp (measurable_const.prodMk measurable_id))
      (hB.comp (measurable_const.prodMk measurable_id))
      ha hb (fun x => hAb (θ,x)) (fun y => hBb (θ,y))]
  exact embedded_pairing_angular_swap σ μ ν u v hu hv A B hA hB _ hq ha hb hc hAb hBb hqb

end
end Falconer
