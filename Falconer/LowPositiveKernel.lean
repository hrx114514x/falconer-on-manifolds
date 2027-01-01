import Falconer.ActualConditionalProjection
import Mathlib.Analysis.Distribution.FourierSchwartz

/-! Positive low-frequency collision reduction and exact scaled decay of a
fixed smooth radial cutoff. No density of the distance law is required. -/

open Set MeasureTheory
open scoped ENNReal FourierTransform SchwartzMap
namespace Falconer

noncomputable def lowDistanceEnergy {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (u : X → ℝ) (r : ℝ) : ℝ :=
  (∫ x, Real.cos (r*u x) ∂μ)^2 + (∫ x, Real.sin (r*u x) ∂μ)^2

theorem lowDistanceEnergy_nonneg {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (u : X → ℝ) (r : ℝ) :
    0 ≤ lowDistanceEnergy μ u r := by
  unfold lowDistanceEnergy
  positivity

theorem continuous_lowDistanceEnergy {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] (u : X → ℝ) (hu : Measurable u) :
    Continuous (lowDistanceEnergy μ u) := by
  unfold lowDistanceEnergy
  have hc : Continuous (fun r : ℝ => ∫ x, Real.cos (r*u x) ∂μ) := by
    apply continuous_of_dominated (bound := fun _ : X => (1:ℝ))
    · intro r
      exact (Real.continuous_cos.measurable.comp (measurable_const.mul hu)).aestronglyMeasurable
    · intro r
      exact Filter.Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs]
        exact Real.abs_cos_le_one _
    · exact integrable_const _
    · exact Filter.Eventually.of_forall fun x =>
        Real.continuous_cos.comp (continuous_id.mul continuous_const)
  have hs : Continuous (fun r : ℝ => ∫ x, Real.sin (r*u x) ∂μ) := by
    apply continuous_of_dominated (bound := fun _ : X => (1:ℝ))
    · intro r
      exact (Real.continuous_sin.measurable.comp (measurable_const.mul hu)).aestronglyMeasurable
    · intro r
      exact Filter.Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs]
        exact Real.abs_sin_le_one _
    · exact integrable_const _
    · exact Filter.Eventually.of_forall fun x =>
        Real.continuous_sin.comp (continuous_id.mul continuous_const)
  exact (hc.pow 2).add (hs.pow 2)

theorem lowDistanceEnergy_even {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (u : X → ℝ) (r : ℝ) :
    lowDistanceEnergy μ u (-r) = lowDistanceEnergy μ u r := by
  unfold lowDistanceEnergy
  simp_rw [neg_mul, Real.cos_neg, Real.sin_neg, integral_neg, neg_sq]

/-- Compact triangular support gives collision mass on any tolerance
δ ≤ π/B, with exact inverse-scale cost 2/B and frequency band [0,B].
The law need only be the image of a measurable real-valued distance. -/
theorem lowDistance_collision_energy {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] (u : X → ℝ) (hu : Measurable u)
    {B δ : ℝ} (hB : 0 < B) (hδ : B * δ ≤ Real.pi) :
    ENNReal.ofReal ((2/Real.pi)^2) * (μ.prod μ)
      {p : X × X | |u p.1-u p.2| ≤ δ} ≤
    ENNReal.ofReal ((2/B) * ∫ r in (0:ℝ)..B, lowDistanceEnergy μ u r) := by
  let H := B / 2
  have hH : 0 < H := by dsimp [H]; positivity
  have ht : 2 * H = B := by dsimp [H]; ring
  have hh : H⁻¹ = 2/B := by dsimp [H]; field_simp
  have hi : IntervalIntegrable (lowDistanceEnergy μ u) volume 0 (2*H) :=
    (continuous_lowDistanceEnergy μ u hu).intervalIntegrable _ _
  have h := projection_pair_event_radial_energy μ u hu hH hi
  rw [ht, hh] at h
  refine le_trans (mul_le_mul_left' (measure_mono ?_) _) h
  intro p hp
  change |u p.1-u p.2| ≤ δ at hp
  change |H * (u p.1-u p.2)| ≤ Real.pi/2
  rw [abs_mul, abs_of_pos hH]
  dsimp [H]
  calc
    _ ≤ (B/2)*δ := mul_le_mul_of_nonneg_left hp (by positivity)
    _ ≤ _ := by linarith

/-- Dyadic collision tolerance matches the exact low band without any R-loss. -/
theorem dyadic_lowDistance_collision_energy {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] (u : X → ℝ) (hu : Measurable u)
    (t : ℕ) :
    ENNReal.ofReal ((2/Real.pi)^2) * (μ.prod μ)
      {p : X × X | |u p.1-u p.2| ≤ ((2:ℝ)^t)⁻¹} ≤
    ENNReal.ofReal ((2/(2:ℝ)^t) * ∫ r in (0:ℝ)..(2:ℝ)^t,
      lowDistanceEnergy μ u r) := by
  apply lowDistance_collision_energy μ u hu (by positivity)
  rw [mul_inv_cancel₀ (by positivity : (2:ℝ)^t ≠ 0)]
  linarith [Real.two_le_pi]

/-- Cutoff at frequency B: after change of variables its physical-space
kernel is B times the fixed Schwartz Fourier transform at Bw. -/
theorem lowRadialCutoff_fourier_scale (χ : ℝ → ℂ) {B : ℝ}
    (hB : 0 < B) (w : ℝ) :
    (𝓕 (fun r : ℝ => χ (r/B))) w = B • (𝓕 χ) (B*w) := by
  rw [Real.fourierIntegral_real_eq_integral_exp_smul,
    Real.fourierIntegral_real_eq_integral_exp_smul]
  let G : ℝ → ℂ := fun v => Complex.exp (↑(-2 * Real.pi * v * (B*w)) * Complex.I) • χ v
  have he : (fun v : ℝ => Complex.exp (↑(-2 * Real.pi * v * w) * Complex.I) • χ (v/B)) =
      (fun v : ℝ => G (B⁻¹ * v)) := by
    funext v
    dsimp [G]
    have h1 : -2 * Real.pi * v * w = -2 * Real.pi * (B⁻¹*v) * (B*w) := by
      field_simp
      ring
    rw [h1, div_eq_mul_inv, mul_comm v B⁻¹]
  rw [he, Measure.integral_comp_inv_mul_left G B, abs_of_pos hB]

/-- A fixed smooth cutoff has uniform quadratic spatial decay. The
constant depends only on its Schwartz Fourier seminorms. -/
theorem lowRadialCutoff_decay_constant (χ : 𝓢(ℝ, ℂ)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (B w : ℝ), 0 < B →
      ‖(𝓕 (fun r : ℝ => χ (r/B))) w‖ ≤ B*C*(1+ B*|w|)^(-2:ℝ) := by
  let g : 𝓢(ℝ, ℂ) := SchwartzMap.fourierTransformCLM ℂ χ
  let C₀ := SchwartzMap.seminorm ℝ 0 0 g
  let C₂ := SchwartzMap.seminorm ℝ 2 0 g
  refine ⟨2^2*(C₀+C₂), by positivity, ?_⟩
  intro B w hB
  have hb := SchwartzMap.pow_mul_le_of_le_of_pow_mul_le (k := 0) (l := 2)
    (norm_nonneg (B*w)) (norm_nonneg (g (B*w)))
    (SchwartzMap.norm_le_seminorm ℝ g (B*w))
    (by simpa [C₂] using SchwartzMap.norm_pow_mul_le_seminorm ℝ g 2 (B*w))
  simp only [pow_zero, one_mul, zero_add] at hb
  rw [lowRadialCutoff_fourier_scale χ hB, norm_smul, Real.norm_eq_abs, abs_of_pos hB]
  change B * ‖g (B*w)‖ ≤ _
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos hB] at hb
  calc
    _ ≤ B*(2^2*(C₀+C₂)*(1+B*|w|)^(-2:ℝ)) :=
      mul_le_mul_of_nonneg_left (by simpa [C₀,C₂] using hb) hB.le
    _ = _ := by ring


/-- Weighted radial energy is the average of the actual cosine kernel
over pairs. This applies to an arbitrary finite law. -/
theorem lowDistance_weightedEnergy_pair {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] (u : X → ℝ) (hu : Measurable u)
    (χ : ℝ → ℝ) (hχ : Integrable χ) (hm : Measurable χ) :
    (∫ r, χ r * lowDistanceEnergy μ u r) =
      ∫ p : X × X, (∫ r, χ r * Real.cos (r*(u p.1-u p.2))) ∂μ.prod μ := by
  let f : ℝ → (X × X) → ℝ := fun r p =>
    χ r * Real.cos (r*(u p.1-u p.2))
  have hf : Measurable (Function.uncurry f) := by
    unfold Function.uncurry f
    exact (hm.comp measurable_fst).mul (Real.continuous_cos.measurable.comp
      (measurable_fst.mul ((hu.comp measurable_snd.fst).sub (hu.comp measurable_snd.snd))))
  have hb : Integrable (fun z : ℝ × (X × X) => |χ z.1| * (1:ℝ))
      (volume.prod (μ.prod μ)) := hχ.abs.mul_prod (integrable_const _)
  have hi : Integrable (Function.uncurry f) (volume.prod (μ.prod μ)) := by
    apply hb.mono' hf.aestronglyMeasurable
    filter_upwards [] with z
    unfold Function.uncurry f
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (abs_nonneg _)
  calc
    _ = ∫ r, ∫ p : X × X, f r p ∂μ.prod μ := by
      apply integral_congr_ae
      filter_upwards [] with r
      dsimp [f,lowDistanceEnergy]
      rw [integral_const_mul, projection_pair_cos_energy μ u hu]
    _ = _ := integral_integral_swap hi

/-- Fourier decay of the same fixed cutoff bounds its actual real cosine
kernel, with the usual Fourier convention accounted for in the cosine's
angular frequency argument. -/
theorem lowRadialCutoff_cosine_decay (χ : 𝓢(ℝ, ℂ))
    (hχ : ∀ r, (χ r).im = 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (B w : ℝ), 0 < B →
      (∫ r : ℝ, (χ (r/B)).re * Real.cos (2*Real.pi*r*w)) ≤
        B*C*(1+B*|w|)^(-2:ℝ) := by
  obtain ⟨C,hC,h⟩ := lowRadialCutoff_decay_constant χ
  refine ⟨C,hC,?_⟩
  intro B w hB
  let F : ℝ → ℂ := fun r =>
    Complex.exp (↑(-2 * Real.pi * r * w) * Complex.I) • χ (r/B)
  have hiχ : Integrable (fun r : ℝ => χ (r/B)) := χ.integrable.comp_div hB.ne'
  have hm : Measurable F := by
    unfold F
    fun_prop
  have hi : Integrable F := by
    apply hiχ.norm.mono' hm.aestronglyMeasurable
    filter_upwards [] with r
    dsimp [F]
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  have hEq : (fun r : ℝ => (χ (r/B)).re * Real.cos (2*Real.pi*r*w)) =
      fun r => (F r).re := by
    funext r
    dsimp [F]
    simp only [smul_eq_mul, Complex.mul_re, hχ, mul_zero, sub_zero]
    rw [Complex.exp_re]
    simp
    ring
  rw [hEq]
  have hr := integral_re hi
  change (∫ r, (F r).re) = (∫ r, F r).re at hr
  rw [hr]
  change (∫ r, F r).re ≤ _
  have hF : (∫ r, F r) = (𝓕 (fun r : ℝ => χ (r/B))) w := by
    rw [Real.fourierIntegral_real_eq_integral_exp_smul]
  rw [hF]
  exact (Complex.re_le_norm _).trans (h B w hB)


/-- Conventional Fourier frequency uses 2π in its character. The smaller
triangular support [−B/2,B/2] is inside [−B,B], and still dominates a full
1/B distance collision. -/
theorem lowDistance_collision_conventional {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] (u : X → ℝ) (hu : Measurable u)
    {B : ℝ} (hB : 0 < B) :
    ENNReal.ofReal ((2/Real.pi)^2) * (μ.prod μ)
      {p : X × X | |u p.1-u p.2| ≤ B⁻¹} ≤
    ENNReal.ofReal ((4/B) * ∫ r in (0:ℝ)..B,
      lowDistanceEnergy μ (fun x => 2*Real.pi*u x) r) := by
  let U : X → ℝ := fun x => 2*Real.pi*u x
  have hU : Measurable U := measurable_const.mul hu
  have hδ : (B/2)*(2*Real.pi*B⁻¹) ≤ Real.pi := by
    have he : (B/2)*(2*Real.pi*B⁻¹) = Real.pi := by
      field_simp [hB.ne'] <;> ring
    exact he.le
  have h := lowDistance_collision_energy μ U hU (by positivity : 0 < B/2) hδ
  have hh : 2 / (B/2) = 4/B := by ring
  rw [hh] at h
  refine (le_trans (mul_le_mul_left' (measure_mono ?_) _) h).trans ?_
  · intro p hp
    change |U p.1-U p.2| ≤ 2*Real.pi*B⁻¹
    have hmul : U p.1 - U p.2 = 2*Real.pi*(u p.1-u p.2) := by dsimp [U]; ring
    rw [hmul,abs_mul,abs_of_pos (by positivity : 0 < 2*Real.pi)]
    exact mul_le_mul_of_nonneg_left hp (by positivity)
  · apply ENNReal.ofReal_le_ofReal
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact intervalIntegral.integral_mono_interval le_rfl (by positivity) (by linarith)
      (Filter.Eventually.of_forall fun r => lowDistanceEnergy_nonneg μ U r)
      ((continuous_lowDistanceEnergy μ U hU).intervalIntegrable _ _)

/-- Weighted Fourier energy for the usual 2π-distance character is bounded
by the decaying kernel at the same scale. -/
theorem lowRadialCutoff_weightedEnergy_bound (χ : 𝓢(ℝ, ℂ))
    (hχ : ∀ r, (χ r).im = 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {X : Type*} [MeasurableSpace X]
      (μ : Measure X) [IsFiniteMeasure μ] (u : X → ℝ) (hu : Measurable u)
      (B : ℝ), 0 < B →
      (∫ r, (χ (r/B)).re * lowDistanceEnergy μ (fun x => 2*Real.pi*u x) r) ≤
      ∫ p : X × X, B*C*(1+B*|u p.1-u p.2|)^(-2:ℝ) ∂μ.prod μ := by
  obtain ⟨C,hC,h⟩ := lowRadialCutoff_cosine_decay χ hχ
  refine ⟨C,hC,?_⟩
  intro X inst μ instfin u hu B hB
  let U : X → ℝ := fun x => 2*Real.pi*u x
  let c : ℝ → ℝ := fun r => (χ (r/B)).re
  have hc : Integrable c := (χ.integrable.comp_div hB.ne').re
  have hm : Measurable c := by unfold c; fun_prop
  have hU : Measurable U := measurable_const.mul hu
  rw [lowDistance_weightedEnergy_pair μ U hU c hc hm]
  let f : ℝ → (X × X) → ℝ := fun r p =>
    c r * Real.cos (r*(U p.1-U p.2))
  have hf : Measurable (Function.uncurry f) := by
    unfold Function.uncurry f
    exact (hm.comp measurable_fst).mul (Real.continuous_cos.measurable.comp
      (measurable_fst.mul ((hU.comp measurable_snd.fst).sub (hU.comp measurable_snd.snd))))
  have hb : Integrable (fun z : ℝ × (X × X) => |c z.1| * (1:ℝ))
      (volume.prod (μ.prod μ)) := hc.abs.mul_prod (integrable_const _)
  have hi : Integrable (Function.uncurry f) (volume.prod (μ.prod μ)) := by
    apply hb.mono' hf.aestronglyMeasurable
    filter_upwards [] with z
    unfold Function.uncurry f
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (abs_nonneg _)
  have hg : Integrable (fun p : X × X =>
      B*C*(1+B*|u p.1-u p.2|)^(-2:ℝ)) (μ.prod μ) := by
    apply (integrable_const (B*C)).mono'
    · exact (measurable_const.mul ((measurable_const.add (measurable_const.mul
          (continuous_abs.measurable.comp ((hu.comp measurable_fst).sub (hu.comp measurable_snd))))).pow_const _)).aestronglyMeasurable
    · filter_upwards [] with p
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      apply mul_le_of_le_one_right (by positivity)
      apply Real.rpow_le_one_of_one_le_of_nonpos
      · have : 0 ≤ B*|u p.1-u p.2| := by positivity
        linarith
      · norm_num
  apply integral_mono hi.integral_prod_right hg
  intro p
  change (∫ r, c r * Real.cos (r*(U p.1-U p.2))) ≤ _
  have he (r : ℝ) : r*(U p.1-U p.2) = 2*Real.pi*r*(u p.1-u p.2) := by dsimp [U]; ring
  simp_rw [he]
  exact h B _ hB

end Falconer
