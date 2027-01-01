import Mathlib.Analysis.Distribution.FourierSchwartz
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.Convolution

open Set MeasureTheory
open scoped InnerProductSpace FourierTransform ENNReal
namespace Falconer
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Character with Mathlib's Fourier convention. -/
def spatialFourierChar (x v : E) : ℂ :=
  Complex.exp (↑(-2 * Real.pi * ⟪x,v⟫_ℝ) * Complex.I)

theorem spatialFourierChar_norm (x v : E) : ‖spatialFourierChar x v‖ = 1 := by
  simp [spatialFourierChar, Complex.norm_exp, Complex.mul_re]

theorem continuous_spatialFourierChar :
    Continuous (Function.uncurry (spatialFourierChar : E → E → ℂ)) := by
  exact Complex.continuous_exp.comp
    ((Complex.continuous_ofReal.comp (continuous_const.mul
      (continuous_fst.inner continuous_snd))).mul continuous_const)

theorem spatialFourierChar_sub (x v u : E) :
    spatialFourierChar x (v-u) =
      spatialFourierChar x v * Complex.exp (↑(2 * Real.pi * ⟪u,x⟫_ℝ) * Complex.I) := by
  rw [spatialFourierChar,spatialFourierChar,← Complex.exp_add,inner_sub_right,
    real_inner_comm u x]
  congr 1
  push_cast
  ring

def spatialMeasureFourier (μ : Measure E) (v : E) : ℂ :=
  ∫ x, spatialFourierChar x v ∂μ

theorem spatialMeasureFourier_measurable (μ : Measure E) [SFinite μ] :
    Measurable (spatialMeasureFourier μ) := by
  exact ((continuous_spatialFourierChar.comp continuous_swap).measurable.stronglyMeasurable.integral_prod_right').measurable

theorem spatialMeasureFourier_norm_le (μ : Measure E) [IsFiniteMeasure μ] (v : E) :
    ‖spatialMeasureFourier μ v‖ ≤ μ.real univ := by
  unfold spatialMeasureFourier
  calc
    _ ≤ ∫ x, ‖spatialFourierChar x v‖ ∂μ := norm_integral_le_integral_norm _
    _ = _ := by simp [spatialFourierChar_norm,measureReal_def]

set_option maxHeartbeats 2000000 in
theorem spatialMeasureFourier_convolution_shift
    (μ : Measure E) [IsFiniteMeasure μ] (χ : SchwartzMap E ℂ)
    (hone : ∀ᵐ x ∂μ, χ x = 1) (v : E) :
    spatialMeasureFourier μ v =
      ∫ u, (𝓕 χ) u * spatialMeasureFourier μ (v-u) := by
  let h := SchwartzMap.fourierTransformCLM ℂ χ
  have hh : (h : E → ℂ) = 𝓕 χ := rfl
  let F (u x : E) := h u * spatialFourierChar x (v-u)
  have hnorm (u x : E) : ‖F u x‖ = ‖h u‖ := by simp [F,norm_mul,spatialFourierChar_norm]
  have hpair : Continuous (fun p : E × E => (p.2,v-p.1)) :=
    continuous_snd.prodMk (continuous_const.sub continuous_fst)
  have hchar : Continuous (fun p : E × E => spatialFourierChar p.2 (v-p.1)) :=
    by unfold spatialFourierChar; fun_prop
  have hc : Continuous (Function.uncurry F) := (h.continuous.comp continuous_fst).mul hchar
  have hInt : Integrable (Function.uncurry F) (volume.prod μ) := by
    apply (integrable_prod_iff hc.measurable.aestronglyMeasurable).2
    constructor
    · filter_upwards [] with u
      apply (integrable_const ‖h u‖).mono'
        (hc.comp (continuous_const.prodMk continuous_id)).measurable.aestronglyMeasurable
      exact Filter.Eventually.of_forall (fun x => by simp [Function.uncurry,hnorm])
    · simp_rw [Function.uncurry,hnorm,integral_const]
      exact h.integrable.norm.const_mul _
  have hInv (x : E) :
      (∫ u, Complex.exp (↑(2 * Real.pi * ⟪u,x⟫_ℝ) * Complex.I) * h u) = χ x := by
    calc
      _ = Real.fourierIntegralInv h x := by rw [Real.fourierIntegralInv_eq']; apply integral_congr_ae; exact Filter.Eventually.of_forall (fun x => smul_eq_mul _ _ |>.symm)
      _ = χ x := by rw [hh]; exact χ.integrable.fourier_inversion (hh ▸ h.integrable) χ.continuous.continuousAt
  calc
    spatialMeasureFourier μ v = ∫ x, spatialFourierChar x v * χ x ∂μ := by
      apply integral_congr_ae
      filter_upwards [hone] with x hx
      simp [hx]
    _ = ∫ x, ∫ u, F u x ∂volume ∂μ := by
      apply integral_congr_ae
      filter_upwards [] with x
      simp_rw [F,spatialFourierChar_sub]
      rw [← hInv x,← integral_const_mul]
      congr 1
      funext u
      ring
    _ = ∫ u, ∫ x, F u x ∂μ := (integral_integral_swap hInt).symm
    _ = _ := by
      simp_rw [F,integral_const_mul,spatialMeasureFourier]
      rfl


/-- Weighted Cauchy--Schwarz in a form not requiring a measure density. -/
theorem spatial_weighted_cs {X : Type*} [MeasurableSpace X] (ν : Measure X)
    (w f : X → ℝ) (M : ℝ) (hM : 0 ≤ M)
    (hw : ∀ x, 0 ≤ w x) (hf : ∀ x, 0 ≤ f x)
    (hbound : ∀ x, f x ≤ M)
    (hi : Integrable w ν)
    (hif : Integrable (fun x => w x * f x) ν)
    (hif2 : Integrable (fun x => w x * f x ^ 2) ν) :
    (∫ x, w x * f x ∂ν)^2 ≤
       (∫ x, w x ∂ν) * (∫ x, w x * f x^2 ∂ν) := by
  let A := ∫ x, w x ∂ν
  let B := ∫ x, w x * f x ∂ν
  let C := ∫ x, w x * f x ^ 2 ∂ν
  have hA : 0 ≤ A := integral_nonneg hw
  have hB : 0 ≤ B := integral_nonneg (fun x => mul_nonneg (hw x) (hf x))
  have hBM : B ≤ M*A := by
    rw [← integral_const_mul]
    apply integral_mono hif (hi.const_mul M)
    intro x
    change w x * f x ≤ M * w x
    rw [mul_comm M]
    exact mul_le_mul_of_nonneg_left (hbound x) (hw x)
  change B^2 ≤ A*C
  by_cases hA0 : A = 0
  · have hB0 : B = 0 := by rw [hA0,mul_zero] at hBM; linarith
    simp [hA0,hB0]
  have hpos : 0 < A := lt_of_le_of_ne hA (Ne.symm hA0)
  have hpoly : 0 ≤ ∫ x, w x * (A*f x-B)^2 ∂ν :=
    integral_nonneg (fun x => mul_nonneg (hw x) (sq_nonneg _))
  have heq : (fun x => w x * (A*f x-B)^2) =
      fun x => A^2*(w x*f x^2) - (2*A*B)*(w x*f x) + B^2*w x := by
    funext x
    ring
  rw [heq] at hpoly
  have h1 := hif2.const_mul (A^2)
  have h2 := hif.const_mul (2*A*B)
  have h3 := hi.const_mul (B^2)
  change 0 ≤ ∫ x, ((fun x => A^2*(w x*f x^2)) -
    (fun x => (2*A*B)*(w x*f x))) x + (fun x => B^2*w x) x ∂ν at hpoly
  rw [integral_add (h1.sub h2) h3] at hpoly
  simp only [Pi.sub_apply] at hpoly
  rw [integral_sub h1 h2] at hpoly
  simp_rw [integral_const_mul] at hpoly
  change 0 ≤ A^2*C - (2*A*B)*B + B^2*A at hpoly
  have H : 0 ≤ A*(A*C-B^2) := by nlinarith
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right H hpos)


theorem spatialMeasureFourier_smoothing_shift
    (μ : Measure E) [IsFiniteMeasure μ] (χ : SchwartzMap E ℂ)
    (hone : ∀ᵐ x ∂μ, χ x = 1) (v : E) :
    ‖spatialMeasureFourier μ v‖^2 ≤
      (∫ u, ‖(𝓕 χ) u‖) *
        ∫ u, ‖(𝓕 χ) u‖ * ‖spatialMeasureFourier μ (v-u)‖^2 := by
  let h := SchwartzMap.fourierTransformCLM ℂ χ
  let w (u : E) := ‖h u‖
  let f (u : E) := ‖spatialMeasureFourier μ (v-u)‖
  let M := μ.real univ
  have hM : 0 ≤ M := ENNReal.toReal_nonneg
  have hfB : ∀ u, f u ≤ M := fun u => spatialMeasureFourier_norm_le μ (v-u)
  have hfm : Measurable f :=
    ((spatialMeasureFourier_measurable μ).comp (measurable_const.sub measurable_id)).norm
  have hwm : Measurable w := h.continuous.measurable.norm
  have hw : Integrable w := h.integrable.norm
  have hI : Integrable (fun u => w u * f u) := by
    apply (hw.mul_const M).mono' (hwm.mul hfm).aestronglyMeasurable
    exact Filter.Eventually.of_forall (fun u => by
      rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
      exact mul_le_mul_of_nonneg_left (hfB u) (norm_nonneg _))
  have hI2 : Integrable (fun u => w u * f u^2) := by
    apply (hw.mul_const (M^2)).mono' (hwm.mul (hfm.pow_const 2)).aestronglyMeasurable
    exact Filter.Eventually.of_forall (fun u => by
      rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (sq_nonneg _))]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hfB u) _) (norm_nonneg _))
  have hle : ‖spatialMeasureFourier μ v‖ ≤ ∫ u, w u*f u := by
    rw [spatialMeasureFourier_convolution_shift μ χ hone v]
    calc
      _ ≤ ∫ u, ‖(𝓕 χ) u * spatialMeasureFourier μ (v-u)‖ := norm_integral_le_integral_norm _
      _ = _ := by simp [w,f,h,norm_mul]
  exact (pow_le_pow_left₀ (norm_nonneg _) hle 2).trans
    (spatial_weighted_cs volume w f M hM (fun _ => norm_nonneg _) (fun _ => norm_nonneg _) hfB hw hI hI2)

theorem spatialMeasureFourier_smoothing
    (μ : Measure E) [IsFiniteMeasure μ] (χ : SchwartzMap E ℂ)
    (hone : ∀ᵐ x ∂μ, χ x = 1) (v : E) :
    ‖spatialMeasureFourier μ v‖^2 ≤
      (∫ u, ‖(𝓕 χ) u‖) *
        ∫ u, ‖(𝓕 χ) (v-u)‖ * ‖spatialMeasureFourier μ u‖^2 := by
  have h := spatialMeasureFourier_smoothing_shift μ χ hone v
  rw [← integral_sub_left_eq_self
    (fun u => ‖(𝓕 χ) (v-u)‖ * ‖spatialMeasureFourier μ u‖^2) volume v]
  simpa only [sub_sub_cancel] using h


theorem integrable_spatialFourierChar (μ : Measure E) [IsFiniteMeasure μ] (v : E) :
    Integrable (fun x => spatialFourierChar x v) μ := by
  apply (integrable_const (1:ℝ)).mono'
  · exact ((continuous_spatialFourierChar (E := E)).comp
      (continuous_id.prodMk continuous_const)).measurable.aestronglyMeasurable
  · exact Filter.Eventually.of_forall (fun _ => by simp [spatialFourierChar_norm])

theorem spatialMeasureFourier_normsq_real (μ : Measure E) [IsFiniteMeasure μ] (v : E) :
    ‖spatialMeasureFourier μ ((2*Real.pi)⁻¹ • v)‖^2 =
      (∫ x, Real.cos ⟪v,x⟫_ℝ ∂μ)^2 +
      (∫ x, Real.sin ⟪v,x⟫_ℝ ∂μ)^2 := by
  let w := (2*Real.pi)⁻¹ • v
  have hi := integrable_spatialFourierChar μ w
  have hchar (x : E) : spatialFourierChar x w = Complex.exp (↑(-⟪v,x⟫_ℝ) * Complex.I) := by
    unfold spatialFourierChar w
    rw [real_inner_smul_right,real_inner_comm x v]
    congr 2
    field_simp [Real.pi_ne_zero]
    ring
  change ‖spatialMeasureFourier μ w‖^2 = _
  have hre := integral_re hi
  have him := integral_im hi
  change (∫ x, (spatialFourierChar x w).re ∂μ) = (∫ x, spatialFourierChar x w ∂μ).re at hre
  change (∫ x, (spatialFourierChar x w).im ∂μ) = (∫ x, spatialFourierChar x w ∂μ).im at him
  rw [Complex.sq_norm,Complex.normSq_apply,spatialMeasureFourier,← hre,← him]
  simp_rw [hchar,Complex.exp_re,Complex.exp_im,Complex.mul_re,Complex.mul_im]
  simp [Real.cos_neg,Real.sin_neg,integral_neg,pow_two]


/-- Radian frequency version with the exact dimensional Jacobian. -/
theorem spatialMeasureFourier_radian_smoothing
    (μ : Measure E) [IsFiniteMeasure μ] (χ : SchwartzMap E ℂ)
    (hone : ∀ᵐ x ∂μ, χ x = 1) (v : E) :
    (∫ x, Real.cos ⟪v,x⟫_ℝ ∂μ)^2 +
      (∫ x, Real.sin ⟪v,x⟫_ℝ ∂μ)^2 ≤
      ((2*Real.pi)^Module.finrank ℝ E)⁻¹ * (∫ u, ‖(𝓕 χ) u‖) *
      ∫ u, ‖(𝓕 χ) ((2*Real.pi)⁻¹ • (v-u))‖ *
        ((∫ x, Real.cos ⟪u,x⟫_ℝ ∂μ)^2 +
         (∫ x, Real.sin ⟪u,x⟫_ℝ ∂μ)^2) := by
  let c := 2*Real.pi
  have hc : 0 < c := by dsimp [c]; positivity
  let F (u : E) := ‖(𝓕 χ) (c⁻¹ • v-u)‖ * ‖spatialMeasureFourier μ u‖^2
  let G (u : E) := ‖(𝓕 χ) (c⁻¹ • (v-u))‖ *
      ((∫ x, Real.cos ⟪u,x⟫_ℝ ∂μ)^2 + (∫ x, Real.sin ⟪u,x⟫_ℝ ∂μ)^2)
  have heq : (fun u => F (c⁻¹ • u)) = G := by
    funext u
    dsimp [F,G]
    rw [← smul_sub,spatialMeasureFourier_normsq_real μ u]
  have hscale := Measure.integral_comp_inv_smul_of_nonneg
    (μ := (volume : Measure E)) F hc.le
  rw [heq,smul_eq_mul] at hscale
  have hscale' : (∫ u, F u) = (c^Module.finrank ℝ E)⁻¹ * ∫ u, G u := by
    rw [hscale,← mul_assoc,inv_mul_cancel₀ (pow_ne_zero _ hc.ne'),one_mul]
  have h := spatialMeasureFourier_smoothing μ χ hone (c⁻¹ • v)
  rw [spatialMeasureFourier_normsq_real μ v] at h
  change _ ≤ (∫ u, ‖(𝓕 χ) u‖) * ∫ u, F u at h
  rw [hscale'] at h
  convert h using 1 <;> ring


theorem spatialMeasureFourier_radian_smoothing_majorant
    (χ : SchwartzMap E ℂ)
    (m : ℕ) {A : ℝ} (hA : 0 ≤ A)
    (hdecay : ∀ y : E, ‖(𝓕 χ) y‖ ≤ A*(1+‖y‖)⁻¹^m) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (μ : Measure E) [IsFiniteMeasure μ],
      (∀ᵐ x ∂μ, χ x = 1) → ∀ v : E,
      ENNReal.ofReal (‖spatialMeasureFourier μ ((2*Real.pi)⁻¹ • v)‖^2) ≤
      ENNReal.ofReal C * ∫⁻ u : E, ENNReal.ofReal ((1+‖v-u‖)⁻¹^m) *
        ENNReal.ofReal (‖spatialMeasureFourier μ ((2*Real.pi)⁻¹ • u)‖^2) := by
  let c := 2*Real.pi
  have hc : 0 < c := by dsimp [c]; positivity
  let K := max 1 c
  have hK : 1 ≤ K := le_max_left _ _
  have hKc : c ≤ K := le_max_right _ _
  let D := (c^Module.finrank ℝ E)⁻¹*(∫ u : E, ‖(𝓕 χ) u‖)
  have hD : 0 ≤ D := by
    apply mul_nonneg (by positivity) (integral_nonneg (fun _ => norm_nonneg _))
  let C := D*(A*K^m)
  refine ⟨C,by dsimp [C]; positivity,fun μ _ hone v => ?_⟩
  let G (u : E) := ‖(𝓕 χ) (c⁻¹ • (v-u))‖
  let F (u : E) := ‖spatialMeasureFourier μ (c⁻¹ • u)‖^2
  let h := SchwartzMap.fourierTransformCLM ℂ χ
  have hG : Integrable G := by
    have hh : Integrable (fun u : E => ‖h u‖) (volume : Measure E) := h.integrable.norm
    have h' := hh.comp_smul (inv_ne_zero hc.ne')
    exact h'.comp_sub_left v
  have hfB (u : E) : F u ≤ (μ.real univ)^2 :=
    pow_le_pow_left₀ (norm_nonneg _) (spatialMeasureFourier_norm_le μ _) _
  have hFm : Measurable F := (((spatialMeasureFourier_measurable μ).comp
      (continuous_const.smul continuous_id).measurable).norm).pow_const 2
  have hGF : Integrable (fun u => G u*F u) := by
    apply (hG.mul_const ((μ.real univ)^2)).mono'
      (hG.aestronglyMeasurable.mul hFm.aestronglyMeasurable)
    exact Filter.Eventually.of_forall (fun u => by
      change ‖G u*F u‖ ≤ G u*(μ.real univ)^2
      rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (sq_nonneg _))]
      exact mul_le_mul_of_nonneg_left (hfB u) (norm_nonneg _))
  have hbound (u : E) : G u ≤ A*K^m*(1+‖v-u‖)⁻¹^m := by
    apply (hdecay (c⁻¹ • (v-u))).trans
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hc)]
    have hmul : 1+‖v-u‖ ≤ K*(1+c⁻¹*‖v-u‖) := by
      have h' : 1 ≤ K*c⁻¹ := by
        rw [← div_eq_mul_inv]
        exact (le_div_iff₀ hc).mpr (by simpa using hKc)
      nlinarith [mul_le_mul_of_nonneg_right h' (norm_nonneg (v-u))]
    have hInv : (1+c⁻¹*‖v-u‖)⁻¹ ≤ K*(1+‖v-u‖)⁻¹ := by
      rw [← div_eq_mul_inv]
      apply (le_div_iff₀ (by positivity : 0 < 1+‖v-u‖)).mpr
      calc
        _ ≤ (1+c⁻¹*‖v-u‖)⁻¹*(K*(1+c⁻¹*‖v-u‖)) := mul_le_mul_of_nonneg_left hmul (by positivity)
        _ = _ := by field_simp; ring
    rw [mul_assoc,← mul_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hInv _) hA
  have hreal := spatialMeasureFourier_radian_smoothing μ χ hone v
  simp_rw [← spatialMeasureFourier_normsq_real μ] at hreal
  change F v ≤ D * ∫ u, G u*F u at hreal
  apply (ENNReal.ofReal_le_ofReal hreal).trans
  rw [ENNReal.ofReal_mul hD,
    ofReal_integral_eq_lintegral_ofReal hGF (Filter.Eventually.of_forall (fun u => mul_nonneg (norm_nonneg _) (sq_nonneg _)))]
  unfold C
  rw [ENNReal.ofReal_mul hD, mul_assoc]
  apply mul_le_mul_left'
  have hkernel : Measurable (fun u : E => ENNReal.ofReal ((1+‖v-u‖)⁻¹^m)) :=
    (((measurable_const.sub measurable_id).norm.const_add 1).inv.pow_const m).ennreal_ofReal
  change (∫⁻ u, ENNReal.ofReal (G u * F u)) ≤
    ENNReal.ofReal (A*K^m)*(∫⁻ u, ENNReal.ofReal ((1+‖v-u‖)⁻¹^m)*ENNReal.ofReal (F u))
  rw [← lintegral_const_mul _ (hkernel.mul hFm.ennreal_ofReal)]
  apply lintegral_mono
  intro u
  change ENNReal.ofReal (G u*F u) ≤ ENNReal.ofReal (A*K^m)*(ENNReal.ofReal ((1+‖v-u‖)⁻¹^m)*ENNReal.ofReal (F u))
  rw [ENNReal.ofReal_mul (norm_nonneg _),← mul_assoc,← ENNReal.ofReal_mul (by positivity : 0 ≤ A*K^m)]
  exact mul_le_mul_right' (ENNReal.ofReal_le_ofReal (hbound u)) _

end
end Falconer
