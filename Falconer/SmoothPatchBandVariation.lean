import Falconer.SmoothPatchSignedSmoothing
import Falconer.SmoothPatchL2Endpoint
import Mathlib.MeasureTheory.VectorMeasure.Decomposition.Jordan

/-! Signed band density and total variation. The approximating measures
are finite and positive but need not have compact support. -/
open Set MeasureTheory Metric
open scoped ENNReal
namespace Falconer
noncomputable section

def smoothPatchBandDensity (μ : Measure ℝ) (K : SchwartzMap ℝ ℂ) (R : ℝ) (x : ℝ) : ℂ :=
  ∫ y, R • K (R * (x-y)) ∂μ

theorem smoothPatch_band_eq_smoothing (μ : Measure ℝ) (K : SchwartzMap ℝ ℂ)
    (R x : ℝ) : smoothPatchBandDensity μ K R x =
      smoothPatchSignedDensity μ K R x := by
  simp [smoothPatchBandDensity,smoothPatchSignedDensity,Module.finrank_self,smul_eq_mul]

theorem smoothPatch_band_measurable (μ : Measure ℝ) [IsFiniteMeasure μ]
    (K : SchwartzMap ℝ ℂ) (R : ℝ) : Measurable (smoothPatchBandDensity μ K R) := by
  have he : smoothPatchBandDensity μ K R = smoothPatchSignedDensity μ K R :=
    funext (smoothPatch_band_eq_smoothing μ K R)
  rw [he]
  exact smoothPatch_signed_density_measurable μ K K.continuous R

theorem smoothPatch_band_slice_integrable (μ : Measure ℝ) [IsFiniteMeasure μ]
    (K : SchwartzMap ℝ ℂ) (R x : ℝ) :
    Integrable (fun y => R • K (R * (x-y))) μ := by
  obtain ⟨C,hC,hb⟩ := K.decay 0 0
  apply (integrable_const (|R| * C)).mono'
  · exact (continuous_const.smul
      (K.continuous.comp (continuous_const.mul (continuous_const.sub continuous_id)))).aestronglyMeasurable
  · filter_upwards [] with y
    rw [norm_smul,Real.norm_eq_abs]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    simpa using hb (R*(x-y))

theorem smoothPatch_band_point_lintegral (μ : Measure ℝ) [IsFiniteMeasure μ]
    (K : SchwartzMap ℝ ℂ) (R : ℝ) (hR : 0 < R) (x : ℝ) :
    ENNReal.ofReal ‖smoothPatchBandDensity μ K R x‖ ≤
      ∫⁻ y, ENNReal.ofReal (R*‖K (R*(x-y))‖) ∂μ := by
  have hi := smoothPatch_band_slice_integrable μ K R x
  calc
    _ ≤ ENNReal.ofReal (∫ y, ‖R • K (R*(x-y))‖ ∂μ) :=
      ENNReal.ofReal_le_ofReal (norm_integral_le_integral_norm _)
    _ = _ := by
      rw [ofReal_integral_eq_lintegral_ofReal hi.norm (Filter.Eventually.of_forall fun _ => norm_nonneg _)]
      simp_rw [norm_smul,Real.norm_eq_abs,abs_of_pos hR]

theorem smoothPatch_band_kernel_l1 (K : SchwartzMap ℝ ℂ) (R : ℝ) (hR : 0 < R)
    (y : ℝ) :
    (∫⁻ x : ℝ, ENNReal.ofReal (R*‖K (R*(x-y))‖)) =
      ENNReal.ofReal (∫ u : ℝ, ‖K u‖) := by
  have hi : Integrable (fun x : ℝ => R*‖K (R*(x-y))‖) := by
    have hi0 : Integrable (fun x : ℝ => ‖K x‖) := K.integrable.norm
    have hi1 := hi0.comp_smul hR.ne'
    exact (hi1.comp_sub_right y).const_mul R
  rw [← ofReal_integral_eq_lintegral_ofReal hi (Filter.Eventually.of_forall fun _ => by positivity)]
  congr 1
  rw [integral_const_mul]
  rw [integral_sub_right_eq_self (μ := volume) (fun x : ℝ => ‖K (R*x)‖) y]
  have h := Measure.integral_comp_smul_of_nonneg (μ := (volume : Measure ℝ))
      (fun x : ℝ => ‖K x‖) R (hR := hR.le)
  simp only [smul_eq_mul,Module.finrank_self,pow_one] at h
  rw [h,← mul_assoc,mul_inv_cancel₀ hR.ne',one_mul]

theorem smoothPatch_band_l1 (μ : Measure ℝ) [IsFiniteMeasure μ]
    (K : SchwartzMap ℝ ℂ) (R : ℝ) (hR : 0 < R) :
    (∫⁻ x, ENNReal.ofReal ‖smoothPatchBandDensity μ K R x‖) ≤
      ENNReal.ofReal (∫ u : ℝ, ‖K u‖) * μ univ := by
  have hW : Measurable (fun p : ℝ × ℝ =>
      ENNReal.ofReal (R*‖K (R*(p.1-p.2))‖)) := by
    exact ENNReal.continuous_ofReal.measurable.comp
      (continuous_const.mul (K.continuous.comp
        (continuous_const.mul (continuous_fst.sub continuous_snd))).norm).measurable
  calc
    _ ≤ ∫⁻ x, ∫⁻ y, ENNReal.ofReal (R*‖K (R*(x-y))‖) ∂μ :=
      lintegral_mono (smoothPatch_band_point_lintegral μ K R hR)
    _ = ∫⁻ y, (∫⁻ x, ENNReal.ofReal (R*‖K (R*(x-y))‖)) ∂μ :=
      lintegral_lintegral_swap hW.aemeasurable
    _ = _ := by
      simp_rw [smoothPatch_band_kernel_l1 K R hR]
      rw [lintegral_const]

theorem smoothPatch_band_add (μ ν : Measure ℝ) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (K : SchwartzMap ℝ ℂ) (R x : ℝ) :
    smoothPatchBandDensity (μ+ν) K R x =
      smoothPatchBandDensity μ K R x + smoothPatchBandDensity ν K R x := by
  unfold smoothPatchBandDensity
  exact integral_add_measure (smoothPatch_band_slice_integrable μ K R x)
    (smoothPatch_band_slice_integrable ν K R x)

theorem smoothPatch_band_jordan_balance (μ ν : Measure ℝ) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    μ + (μ.toSignedMeasure - ν.toSignedMeasure).toJordanDecomposition.negPart =
      ν + (μ.toSignedMeasure - ν.toSignedMeasure).toJordanDecomposition.posPart := by
  let j := (μ.toSignedMeasure - ν.toSignedMeasure).toJordanDecomposition
  have h : j.posPart.toSignedMeasure - j.negPart.toSignedMeasure =
      μ.toSignedMeasure - ν.toSignedMeasure :=
    SignedMeasure.toSignedMeasure_toJordanDecomposition _
  have he : μ.toSignedMeasure + j.negPart.toSignedMeasure =
      ν.toSignedMeasure + j.posPart.toSignedMeasure := by
    simpa [add_comm] using (sub_eq_sub_iff_add_eq_add.mp h).symm
  rw [← Measure.toSignedMeasure_add,← Measure.toSignedMeasure_add] at he
  ext s hs
  have H := congrArg (fun t : SignedMeasure ℝ => t s) he
  change (μ+j.negPart).toSignedMeasure s = (ν+j.posPart).toSignedMeasure s at H
  rw [Measure.toSignedMeasure_apply_measurable hs,Measure.toSignedMeasure_apply_measurable hs] at H
  exact (ENNReal.toReal_eq_toReal (measure_ne_top _ _) (measure_ne_top _ _)).mp H

theorem smoothPatch_band_tv_l1 (μ ν : Measure ℝ) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (K : SchwartzMap ℝ ℂ) (R : ℝ) (hR : 0 < R) :
    (∫⁻ x, ENNReal.ofReal ‖smoothPatchBandDensity μ K R x -
      smoothPatchBandDensity ν K R x‖) ≤
      ENNReal.ofReal (∫ u : ℝ, ‖K u‖) *
        (μ.toSignedMeasure-ν.toSignedMeasure).totalVariation univ := by
  let j := (μ.toSignedMeasure - ν.toSignedMeasure).toJordanDecomposition
  have he : μ+j.negPart = ν+j.posPart := smoothPatch_band_jordan_balance μ ν
  have hD (x : ℝ) : smoothPatchBandDensity μ K R x - smoothPatchBandDensity ν K R x =
      smoothPatchBandDensity j.posPart K R x - smoothPatchBandDensity j.negPart K R x := by
    have h := congrArg (fun m => smoothPatchBandDensity m K R x) he
    change smoothPatchBandDensity (μ+j.negPart) K R x = smoothPatchBandDensity (ν+j.posPart) K R x at h
    rw [smoothPatch_band_add,smoothPatch_band_add] at h
    exact sub_eq_sub_iff_add_eq_add.mpr (by simpa [add_comm] using h)
  calc
    _ ≤ ∫⁻ x, (ENNReal.ofReal ‖smoothPatchBandDensity j.posPart K R x‖ +
        ENNReal.ofReal ‖smoothPatchBandDensity j.negPart K R x‖) := by
      apply lintegral_mono
      intro x
      change ENNReal.ofReal ‖smoothPatchBandDensity μ K R x - smoothPatchBandDensity ν K R x‖ ≤
        ENNReal.ofReal ‖smoothPatchBandDensity j.posPart K R x‖ + ENNReal.ofReal ‖smoothPatchBandDensity j.negPart K R x‖
      rw [hD,← ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _)]
      exact ENNReal.ofReal_le_ofReal (norm_sub_le _ _)
    _ = _ + _ := lintegral_add_left
      (smoothPatch_band_measurable j.posPart K R).norm.ennreal_ofReal _
    _ ≤ _ := by
      refine (add_le_add (smoothPatch_band_l1 j.posPart K R hR)
        (smoothPatch_band_l1 j.negPart K R hR)).trans_eq ?_
      rw [← mul_add]
      rfl

theorem smoothPatch_band_moment_integrable (K : SchwartzMap ℝ ℂ) (n : ℕ) :
    Integrable (fun u : ℝ => ‖u‖^n * ‖K u‖) volume := by
  have h := (K.integrable_pow_mul volume n).norm
  simpa [norm_smul,Real.norm_eq_abs,abs_of_nonneg (pow_nonneg (norm_nonneg _) _)] using h

theorem smoothPatch_band_kernel_moment (K : SchwartzMap ℝ ℂ) (R : ℝ) (hR : 0 < R)
    (n : ℕ) (y : ℝ) :
    (∫⁻ x : ℝ, ENNReal.ofReal (R*(‖R*(x-y)‖^n*‖K (R*(x-y))‖))) =
      ENNReal.ofReal (∫ u : ℝ, ‖u‖^n*‖K u‖) := by
  let F (u : ℝ) := ‖u‖^n * ‖K u‖
  have hi0 : Integrable F volume := smoothPatch_band_moment_integrable K n
  have hi : Integrable (fun x : ℝ => R*F (R*(x-y))) := by
    exact ((hi0.comp_smul hR.ne').comp_sub_right y).const_mul R
  change (∫⁻ x : ℝ, ENNReal.ofReal (R*F (R*(x-y)))) = _
  rw [← ofReal_integral_eq_lintegral_ofReal hi (Filter.Eventually.of_forall fun _ => by dsimp [F]; positivity)]
  congr 1
  rw [integral_const_mul,integral_sub_right_eq_self (μ := volume) (fun x : ℝ => F (R*x)) y]
  have h := Measure.integral_comp_smul_of_nonneg (μ := (volume : Measure ℝ))
      F R (hR := hR.le)
  simp only [smul_eq_mul,Module.finrank_self,pow_one] at h
  rw [h,← mul_assoc,mul_inv_cancel₀ hR.ne',one_mul]

theorem smoothPatch_band_outside_kernel (K : SchwartzMap ℝ ℂ) (R : ℝ) (hR : 0 < R)
    (n : ℕ) (a b y : ℝ) (hy : y ∈ Icc a b) :
    (∫⁻ x in (Icc (a-1) (b+1))ᶜ, ENNReal.ofReal (R*‖K (R*(x-y))‖)) ≤
      ENNReal.ofReal (R⁻¹^n) * ENNReal.ofReal (∫ u : ℝ, ‖u‖^n*‖K u‖) := by
  have hO : MeasurableSet (Icc (a-1) (b+1))ᶜ := measurableSet_Icc.compl
  calc
    _ = ∫⁻ x, ((Icc (a-1) (b+1))ᶜ).indicator
        (fun x => ENNReal.ofReal (R*‖K (R*(x-y))‖)) x := (lintegral_indicator hO _).symm
    _ ≤ ∫⁻ x, ENNReal.ofReal (R⁻¹^n) *
        ENNReal.ofReal (R*(‖R*(x-y)‖^n*‖K (R*(x-y))‖)) := by
      apply lintegral_mono
      intro x
      change ((Icc (a-1) (b+1))ᶜ).indicator (fun x => ENNReal.ofReal (R*‖K (R*(x-y))‖)) x ≤
        ENNReal.ofReal (R⁻¹^n) * ENNReal.ofReal (R*(‖R*(x-y)‖^n*‖K (R*(x-y))‖))
      by_cases hx : x ∈ (Icc (a-1) (b+1))ᶜ
      · rw [indicator_of_mem hx,← ENNReal.ofReal_mul (by positivity)]
        apply ENNReal.ofReal_le_ofReal
        have hx' : 1 ≤ |x-y| := by
          simp only [mem_compl_iff,mem_Icc,not_and_or,not_le] at hx
          rcases hx with hx | hx
          · rw [abs_of_nonpos (by linarith [hy.1])]
            linarith [hy.1]
          · rw [abs_of_nonneg (by linarith [hy.2])]
            linarith [hy.2]
        have hbase : 1 ≤ R⁻¹ * ‖R*(x-y)‖ := by
          rw [norm_mul,Real.norm_eq_abs,abs_of_pos hR,← mul_assoc,inv_mul_cancel₀ hR.ne',one_mul,
            Real.norm_eq_abs]
          exact hx'
        have hpow := one_le_pow₀ hbase (n := n)
        rw [mul_pow] at hpow
        calc
          _ = 1*(R*‖K (R*(x-y))‖) := by ring
          _ ≤ (R⁻¹^n*‖R*(x-y)‖^n)*(R*‖K (R*(x-y))‖) :=
            mul_le_mul_of_nonneg_right hpow (by positivity)
          _ = _ := by ring
      · rw [indicator_of_not_mem hx]
        exact zero_le _
    _ = _ := by
      have hm : Measurable (fun x : ℝ => ENNReal.ofReal
          (R*(‖R*(x-y)‖^n*‖K (R*(x-y))‖))) := by
        exact ENNReal.continuous_ofReal.measurable.comp
          (Continuous.measurable (by fun_prop))
      rw [lintegral_const_mul _ hm,smoothPatch_band_kernel_moment K R hR n y]

theorem smoothPatch_band_tail (μ : Measure ℝ) [IsFiniteMeasure μ]
    (K : SchwartzMap ℝ ℂ) (R : ℝ) (hR : 0 < R)
    (n : ℕ) (a b : ℝ) (hμ : ∀ᵐ y ∂μ, y ∈ Icc a b) :
    (∫⁻ x in (Icc (a-1) (b+1))ᶜ, ENNReal.ofReal ‖smoothPatchBandDensity μ K R x‖) ≤
      ENNReal.ofReal (R⁻¹^n) * ENNReal.ofReal (∫ u : ℝ, ‖u‖^n*‖K u‖) * μ univ := by
  have hW : Measurable (fun p : ℝ × ℝ =>
      ENNReal.ofReal (R*‖K (R*(p.1-p.2))‖)) := by
    exact ENNReal.continuous_ofReal.measurable.comp
      (continuous_const.mul (K.continuous.comp
        (continuous_const.mul (continuous_fst.sub continuous_snd))).norm).measurable
  calc
    _ ≤ ∫⁻ x in (Icc (a-1) (b+1))ᶜ, ∫⁻ y, ENNReal.ofReal (R*‖K (R*(x-y))‖) ∂μ :=
      lintegral_mono (smoothPatch_band_point_lintegral μ K R hR)
    _ = ∫⁻ y, (∫⁻ x in (Icc (a-1) (b+1))ᶜ, ENNReal.ofReal (R*‖K (R*(x-y))‖)) ∂μ :=
      lintegral_lintegral_swap hW.aemeasurable
    _ ≤ ∫⁻ _y, ENNReal.ofReal (R⁻¹^n) * ENNReal.ofReal (∫ u : ℝ, ‖u‖^n*‖K u‖) ∂μ := by
      apply lintegral_mono_ae
      filter_upwards [hμ] with y hy
      exact smoothPatch_band_outside_kernel K R hR n a b y hy
    _ = _ := lintegral_const _

theorem smoothPatch_band_local_cs (μ : Measure ℝ) [IsFiniteMeasure μ]
    (K : SchwartzMap ℝ ℂ) (R : ℝ) (S : Set ℝ) (hS : MeasurableSet S) :
    (∫⁻ x in S, ENNReal.ofReal ‖smoothPatchBandDensity μ K R x‖) ≤
      (volume S)^(1/2:ℝ) *
      (∫⁻ x, ENNReal.ofReal (‖smoothPatchBandDensity μ K R x‖^2))^(1/2:ℝ) := by
  let f := fun _ : ℝ => (1:ℝ≥0∞)
  let g := fun x => ENNReal.ofReal ‖smoothPatchBandDensity μ K R x‖
  have hp : (2:ℝ).HolderConjugate 2 := by norm_num [Real.holderConjugate_iff]
  have hg : Measurable g := (smoothPatch_band_measurable μ K R).norm.ennreal_ofReal
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq ((volume : Measure ℝ).restrict S) hp
    (f := f) (g := g) measurable_const.aemeasurable hg.aemeasurable
  simp only [f,g,Pi.mul_apply,one_mul,ENNReal.one_rpow,lintegral_const,
    Measure.restrict_apply MeasurableSet.univ,univ_inter,ENNReal.rpow_two,
    ← ENNReal.ofReal_pow (norm_nonneg _),one_pow,one_mul] at h
  refine h.trans (mul_le_mul_left' ?_ _)
  exact ENNReal.rpow_le_rpow (lintegral_mono' Measure.restrict_le_self le_rfl) (by norm_num)

theorem smoothPatch_band_tv_shell_tail (μ ν : Measure ℝ) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (K : SchwartzMap ℝ ℂ) (R : ℝ) (hR : 0 < R)
    (n : ℕ) (a b : ℝ) (hμ : ∀ᵐ y ∂μ, y ∈ Icc a b) :
    (∫⁻ x, ENNReal.ofReal ‖smoothPatchBandDensity μ K R x‖) ≤
      ENNReal.ofReal (∫ u : ℝ, ‖K u‖) *
        (μ.toSignedMeasure-ν.toSignedMeasure).totalVariation univ +
      (volume (Icc (a-1) (b+1)))^(1/2:ℝ) *
        (∫⁻ x, ENNReal.ofReal (‖smoothPatchBandDensity ν K R x‖^2))^(1/2:ℝ) +
      ENNReal.ofReal (R⁻¹^n) * ENNReal.ofReal (∫ u : ℝ, ‖u‖^n*‖K u‖) * μ univ := by
  let S := Icc (a-1) (b+1)
  let f := smoothPatchBandDensity μ K R
  let g := smoothPatchBandDensity ν K R
  have hf : Measurable f := smoothPatch_band_measurable μ K R
  have hg : Measurable g := smoothPatch_band_measurable ν K R
  have hi : (∫⁻ x in S, ENNReal.ofReal ‖f x‖) ≤
      ENNReal.ofReal (∫ u : ℝ, ‖K u‖) *
        (μ.toSignedMeasure-ν.toSignedMeasure).totalVariation univ +
      (volume S)^(1/2:ℝ) * (∫⁻ x, ENNReal.ofReal (‖g x‖^2))^(1/2:ℝ) := by
    calc
      _ ≤ ∫⁻ x in S, ENNReal.ofReal ‖f x-g x‖ + ENNReal.ofReal ‖g x‖ := by
        apply lintegral_mono
        intro x
        change ENNReal.ofReal ‖f x‖ ≤ ENNReal.ofReal ‖f x-g x‖ + ENNReal.ofReal ‖g x‖
        rw [← ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _)]
        apply ENNReal.ofReal_le_ofReal
        calc
          _ = ‖f x-g x+g x‖ := by rw [sub_add_cancel]
          _ ≤ _ := norm_add_le _ _
      _ = _ + _ := lintegral_add_left ((hf.sub hg).norm.ennreal_ofReal) _
      _ ≤ _ := add_le_add
        ((lintegral_mono' Measure.restrict_le_self le_rfl).trans (smoothPatch_band_tv_l1 μ ν K R hR))
        (smoothPatch_band_local_cs ν K R S measurableSet_Icc)
  rw [← lintegral_add_compl _ (show MeasurableSet S from measurableSet_Icc)]
  exact add_le_add hi (smoothPatch_band_tail μ K R hR n a b hμ)

/-- The fixed-target band decay follows from small TV and the approximant's
squared band estimate. The tail is controlled by the fixed target alone. -/
theorem smoothPatch_band_decay
    (μ ν : Measure ℝ) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (K : SchwartzMap ℝ ℂ) (R : ℝ) (hR : 1 ≤ R)
    (n : ℕ) (a b : ℝ) (hμ : ∀ᵐ y ∂μ, y ∈ Icc a b)
    (A B e γ δ : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hδe : δ ≤ e) (hδγ : δ ≤ γ/2) (hδn : δ ≤ (n:ℝ))
    (hTV : (μ.toSignedMeasure-ν.toSignedMeasure).totalVariation univ ≤
      ENNReal.ofReal (A*R^(-e)))
    (hL2 : (∫⁻ x, ENNReal.ofReal (‖smoothPatchBandDensity ν K R x‖^2)) ≤
      ENNReal.ofReal (B*R^(-γ))) :
    (∫⁻ x, ENNReal.ofReal ‖smoothPatchBandDensity μ K R x‖) ≤
      ENNReal.ofReal ((A*(∫ u : ℝ, ‖K u‖) +
        (max 0 (b+1-(a-1)))^(1/2:ℝ)*B^(1/2:ℝ) +
        (∫ u : ℝ, ‖u‖^n*‖K u‖)*μ.real univ)*R^(-δ)) := by
  have hp : 0 < R := zero_lt_one.trans_le hR
  have hK1 : 0 ≤ ∫ u : ℝ, ‖K u‖ := integral_nonneg fun _ => norm_nonneg _
  have hKn : 0 ≤ ∫ u : ℝ, ‖u‖^n*‖K u‖ := integral_nonneg fun _ => by positivity
  have h1 := smoothPatch_band_tv_shell_tail μ ν K R hp n a b hμ
  refine h1.trans ?_
  rw [Real.volume_Icc,← ENNReal.ofReal_toReal (measure_ne_top μ univ)]
  have hv : 0 ≤ max 0 (b+1-(a-1)) := le_max_left _ _
  have he : ENNReal.ofReal (b+1-(a-1)) = ENNReal.ofReal (max 0 (b+1-(a-1))) := by
    by_cases h : 0 ≤ b+1-(a-1)
    · rw [max_eq_right h]
    · rw [max_eq_left (le_of_not_ge h),ENNReal.ofReal_eq_zero.mpr (le_of_not_ge h),ENNReal.ofReal_zero]
  rw [he]
  have h2 : ENNReal.ofReal (∫ u : ℝ, ‖K u‖) *
      (μ.toSignedMeasure-ν.toSignedMeasure).totalVariation univ ≤
      ENNReal.ofReal (A*(∫ u : ℝ, ‖K u‖)*R^(-δ)) := by
    refine (mul_le_mul_left' hTV _).trans ?_
    rw [← ENNReal.ofReal_mul hK1]
    apply ENNReal.ofReal_le_ofReal
    rw [mul_comm A (∫ u : ℝ, ‖K u‖),mul_assoc]
    apply mul_le_mul_of_nonneg_left _ hK1
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hR (by linarith)) hA
  have h3 : ENNReal.ofReal (max 0 (b+1-(a-1))) ^ (1/2:ℝ) *
      (∫⁻ x, ENNReal.ofReal (‖smoothPatchBandDensity ν K R x‖^2))^(1/2:ℝ) ≤
      ENNReal.ofReal ((max 0 (b+1-(a-1)))^(1/2:ℝ)*B^(1/2:ℝ)*R^(-δ)) := by
    refine (mul_le_mul_left' (ENNReal.rpow_le_rpow hL2 (by norm_num : 0 ≤ (1/2:ℝ))) _).trans ?_
    rw [ENNReal.ofReal_rpow_of_nonneg hv (by norm_num),
      ENNReal.ofReal_rpow_of_nonneg (by positivity : 0 ≤ B*R^(-γ)) (by norm_num),
      ← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    rw [Real.mul_rpow hB (by positivity),← Real.rpow_mul hp.le,mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact Real.rpow_le_rpow_of_exponent_le hR (by linarith)
  have h4 : ENNReal.ofReal (R⁻¹^n) * ENNReal.ofReal (∫ u : ℝ, ‖u‖^n*‖K u‖) *
      ENNReal.ofReal (μ univ).toReal ≤
      ENNReal.ofReal ((∫ u : ℝ, ‖u‖^n*‖K u‖)*μ.real univ*R^(-δ)) := by
    rw [← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    rw [← Real.rpow_natCast,← Real.rpow_neg_one,← Real.rpow_mul hp.le]
    calc
      _ = ((∫ u : ℝ, ‖u‖^n*‖K u‖)*μ.real univ)*R^(-(n:ℝ)) := by
        rw [neg_one_mul,measureReal_def]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hR (by linarith))
          (by positivity)
  refine (add_le_add (add_le_add h2 h3) h4).trans_eq ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  ring

end
end Falconer
