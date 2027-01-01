import Falconer.SmoothPatchSchurRadial
import Mathlib.Analysis.Distribution.FourierSchwartz
import Mathlib.MeasureTheory.Integral.Prod

/-! Physical-space signed smoothing. No positivity of the convolution
kernel or Plancherel is required. The original measure is unchanged. -/
open Set Metric MeasureTheory
open scoped ENNReal
namespace Falconer
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

def smoothPatchSignedDensity (μ : Measure E) (K : E → ℂ) (R : ℝ) (x : E) : ℂ :=
  ∫ y, (R^(Module.finrank ℝ E) : ℝ) • K (R • (x-y)) ∂μ

theorem smoothPatch_signed_frostman_row (μ : Measure E) (R m s C B : ℝ)
    (hR : 0 < R) (hs : 0 ≤ s) (hm : s < m) (hC : 0 ≤ C) (hB : 0 ≤ B)
    (hF : ∀ x : E, ∀ a : ℝ, 0 < a →
        μ (closedBall x a) ≤ ENNReal.ofReal (B*a^s))
    (K : E × E → ℝ≥0∞)
    (hK : ∀ x y, K (x,y) ≤ ENNReal.ofReal (C*(1+R*dist x y)^(-m))) (x : E) :
    ∫⁻ y, K (x,y) ∂μ ≤ ENNReal.ofReal
      (C*B*(2:ℝ)^s/(1-(2:ℝ)^(s-m))*R^(-s)) := by
  have hmeas : Measurable (smoothPatchKernel R⁻¹ m x) :=
    (measurable_const : Measurable (fun _ : E => (1:ℝ≥0∞))).ite
      (measurableSet_le (continuous_const.dist continuous_id).measurable measurable_const)
      (ENNReal.continuous_ofReal.measurable.comp
        ((measurable_const.div (continuous_const.dist continuous_id).measurable).pow_const _))
  calc
    _ ≤ ∫⁻ y, ENNReal.ofReal C * smoothPatchKernel R⁻¹ m x y ∂μ := by
      apply lintegral_mono
      intro y
      refine (hK x y).trans ?_
      rw [ENNReal.ofReal_mul hC]
      exact mul_le_mul_left' (smoothPatch_decay_le_clipped R m hR (hs.trans hm.le) x y) _
    _ = ENNReal.ofReal C * ∫⁻ y, smoothPatchKernel R⁻¹ m x y ∂μ :=
      lintegral_const_mul _ hmeas
    _ ≤ _ := by
      refine (mul_le_mul_left' (smoothPatchKernel_integral μ R⁻¹ m s B
        (inv_pos.mpr hR) hs hm hB hF x) _).trans_eq ?_
      rw [← ENNReal.ofReal_mul hC,Real.inv_rpow hR.le,← Real.rpow_neg hR.le]
      congr 1
      ring

theorem smoothPatch_signed_density_measurable (μ : Measure E) [IsFiniteMeasure μ]
    (K : E → ℂ) (hK : Continuous K) (R : ℝ) :
    Measurable (smoothPatchSignedDensity μ K R) := by
  have h : Continuous (fun p : E × E =>
      (R^(Module.finrank ℝ E) : ℝ) • K (R • (p.1-p.2))) := by fun_prop
  exact h.measurable.stronglyMeasurable.integral_prod_right'.measurable

theorem smoothPatch_signed_density_bounds
    (μ : Measure E) [IsFiniteMeasure μ] (ν : Measure E) [ν.IsAddHaarMeasure]
    (K : E → ℂ) (hK : Continuous K)
    (R m s C B : ℝ) (hR : 0 < R) (hs : 0 ≤ s) (hms : s < m)
    (hmd : (Module.finrank ℝ E:ℝ) < m) (hC : 0 ≤ C) (hB : 0 ≤ B)
    (hdecay : ∀ x, ‖K x‖ ≤ C*(1+‖x‖)^(-m))
    (hF : ∀ x : E, ∀ a : ℝ, 0 < a →
        μ (closedBall x a) ≤ ENNReal.ofReal (B*a^s)) :
    let d : ℝ := Module.finrank ℝ E
    let L := C*B*(2:ℝ)^s/(1-(2:ℝ)^(s-m))
    let A := C*(ν (ball 0 1)).toReal*(2:ℝ)^d/(1-(2:ℝ)^(d-m))
    (∀ x, ‖smoothPatchSignedDensity μ K R x‖ ≤ L*R^(d-s)) ∧
    (∫⁻ x, ENNReal.ofReal ‖smoothPatchSignedDensity μ K R x‖ ∂ν) ≤
      ENNReal.ofReal A * μ univ ∧
    (∫⁻ x, ENNReal.ofReal (‖smoothPatchSignedDensity μ K R x‖^2) ∂ν) ≤
      ENNReal.ofReal (L*A*R^(d-s))*μ univ := by
  dsimp only
  let d : ℝ := Module.finrank ℝ E
  let L := C*B*(2:ℝ)^s/(1-(2:ℝ)^(s-m))
  let A := C*(ν (ball 0 1)).toReal*(2:ℝ)^d/(1-(2:ℝ)^(d-m))
  let W (p : E × E) := ENNReal.ofReal ‖K (R • (p.1-p.2))‖
  let g := smoothPatchSignedDensity μ K R
  have hL : 0 ≤ L := by
    dsimp [L]
    have h := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num : 1 < (2:ℝ)) (sub_neg.mpr hms)
    exact div_nonneg (by positivity) (by linarith)
  have hA : 0 ≤ A := by
    dsimp [A,d]
    have h := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num : 1 < (2:ℝ)) (sub_neg.mpr hmd)
    exact div_nonneg (by positivity) (by linarith)
  have hW : ∀ x y, W (x,y) ≤ ENNReal.ofReal (C*(1+R*dist x y)^(-m)) := by
    intro x y
    apply ENNReal.ofReal_le_ofReal
    simpa [norm_smul,Real.norm_eq_abs,abs_of_pos hR,dist_eq_norm] using hdecay (R • (x-y))
  have hWm : Measurable W := by
    apply ENNReal.continuous_ofReal.measurable.comp
    exact (hK.comp (continuous_const.smul (continuous_fst.sub continuous_snd))).norm.measurable
  have hpoint (x : E) : ENNReal.ofReal ‖g x‖ ≤
      ENNReal.ofReal (R^d) * ∫⁻ y, W (x,y) ∂μ := by
    have hi : Integrable (fun y => K (R • (x-y))) μ := by
      apply (integrable_const C).mono'
      · exact (hK.comp (continuous_const.smul (continuous_const.sub continuous_id))).aestronglyMeasurable
      · filter_upwards [] with y
        refine (hdecay _).trans ?_
        calc
          _ ≤ C * 1 := mul_le_mul_of_nonneg_left (show _ ≤ 1 by
            rw [Real.rpow_neg (by positivity)]
            apply inv_le_one_of_one_le₀
            exact Real.one_le_rpow (le_add_of_nonneg_right (norm_nonneg _)) (hs.trans hms.le)) hC
          _ = C := mul_one _
    change ENNReal.ofReal ‖∫ y, (R^Module.finrank ℝ E : ℝ) • K (R • (x-y)) ∂μ‖ ≤ _
    rw [integral_smul,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity),
      ← Real.rpow_natCast]
    rw [ENNReal.ofReal_mul (by positivity)]
    apply mul_le_mul_left'
    refine (ENNReal.ofReal_le_ofReal (norm_integral_le_integral_norm _)).trans_eq ?_
    exact ofReal_integral_eq_lintegral_ofReal hi.norm (Filter.Eventually.of_forall fun _ => norm_nonneg _)
  have hinf (x : E) : ‖g x‖ ≤ L*R^(d-s) := by
    have h := hpoint x |>.trans (mul_le_mul_left'
      (smoothPatch_signed_frostman_row μ R m s C B hR hs hms hC hB hF W hW x) _)
    change _ ≤ ENNReal.ofReal (R^d)*ENNReal.ofReal (L*R^(-s)) at h
    rw [← ENNReal.ofReal_mul (by positivity),← mul_assoc, mul_comm (R^d) L,mul_assoc,
        ← Real.rpow_add hR,show d + -s = d-s by ring] at h
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp h
  have hone : (∫⁻ x, ENNReal.ofReal ‖g x‖ ∂ν) ≤ ENNReal.ofReal A * μ univ := by
    calc
      _ ≤ ∫⁻ x, ENNReal.ofReal (R^d) * ∫⁻ y, W (x,y) ∂μ ∂ν := lintegral_mono hpoint
      _ = ENNReal.ofReal (R^d) * ∫⁻ y, ∫⁻ x, W (x,y) ∂ν ∂μ := by
        rw [lintegral_const_mul _ hWm.lintegral_prod_right',lintegral_lintegral_swap hWm.aemeasurable]
      _ ≤ ENNReal.ofReal (R^d)* ∫⁻ y, ENNReal.ofReal (A*R^(-d)) ∂μ := by
        apply mul_le_mul_left'
        apply lintegral_mono
        intro y
        exact smoothPatch_haar_kernel_row ν R m C hR hmd hC (fun p => W (p.2,p.1))
          (fun x y => by rw [dist_comm]; exact hW y x) y
      _ = _ := by
        rw [lintegral_const,← mul_assoc,← ENNReal.ofReal_mul (by positivity),
          ← mul_assoc, mul_comm (R^d) A,mul_assoc,← Real.rpow_add hR]
        simp
  refine ⟨hinf,hone,?_⟩
  calc
    _ ≤ ∫⁻ x, ENNReal.ofReal (L*R^(d-s)) * ENNReal.ofReal ‖g x‖ ∂ν := by
      apply lintegral_mono
      intro x
      change ENNReal.ofReal (‖g x‖^2) ≤ ENNReal.ofReal (L*R^(d-s))*ENNReal.ofReal ‖g x‖
      rw [← ENNReal.ofReal_mul (by positivity)]
      apply ENNReal.ofReal_le_ofReal
      nlinarith [mul_nonneg (sub_nonneg.mpr (hinf x)) (norm_nonneg (g x))]
    _ = ENNReal.ofReal (L*R^(d-s)) * ∫⁻ x, ENNReal.ofReal ‖g x‖ ∂ν :=
      lintegral_const_mul _ (smoothPatch_signed_density_measurable μ K hK R).norm.ennreal_ofReal
    _ ≤ ENNReal.ofReal (L*A*R^(d-s))*μ univ := by
      refine (mul_le_mul_left' hone _).trans_eq ?_
      rw [← mul_assoc,← ENNReal.ofReal_mul (by positivity)]
      congr 2 <;> ring

/-- Bounds centered on the original full-measure support extend to
all coordinate centers with the fixed factor 2^s. -/
theorem smoothPatch_signed_support_frostman
    (μ : Measure E) (S : Set E) (hS : ∀ᵐ z ∂μ, z ∈ S)
    (s B : ℝ) (hs : 0 ≤ s) (hB : 0 ≤ B)
    (hF : ∀ x ∈ S, ∀ a : ℝ, 0 < a →
        μ (closedBall x a) ≤ ENNReal.ofReal (B*a^s)) :
    ∀ x : E, ∀ a : ℝ, 0 < a →
      μ (closedBall x a) ≤ ENNReal.ofReal ((B*(2:ℝ)^s)*a^s) := by
  intro x a ha
  by_cases h : ∃ y ∈ S, y ∈ closedBall x a
  · obtain ⟨y,hyS,hyB⟩ := h
    have hsub : closedBall x a ⊆ closedBall y (2*a) := by
      intro z hz
      rw [mem_closedBall] at hyB hz ⊢
      linarith [dist_triangle z x y, dist_comm x y]
    refine (measure_mono hsub).trans ((hF y hyS (2*a) (by positivity)).trans_eq ?_)
    rw [Real.mul_rpow (by norm_num : 0 ≤ (2:ℝ)) ha.le]
    congr 1
    ring
  · have hnull : μ (closedBall x a) = 0 := by
      apply measure_mono_null (t := Sᶜ) _ (ae_iff.mp hS)
      intro y hy hyS
      exact h ⟨y,hyS,hy⟩
    rw [hnull]
    exact zero_le _

theorem smoothPatch_schwartz_signed_smoothing
    (μ : Measure E) [IsFiniteMeasure μ] (ν : Measure E) [ν.IsAddHaarMeasure]
    (K : SchwartzMap E ℂ) (s B : ℝ) (hs : 0 ≤ s) (hB : 0 ≤ B)
    (hF : ∀ x : E, ∀ a : ℝ, 0 < a →
        μ (closedBall x a) ≤ ENNReal.ofReal (B*a^s)) :
    ∃ A L D : ℝ, 0 ≤ A ∧ 0 ≤ L ∧ 0 ≤ D ∧ ∀ R : ℝ, 0 < R →
      (∀ x, ‖smoothPatchSignedDensity μ K R x‖ ≤
        L * R^((Module.finrank ℝ E:ℝ)-s)) ∧
      (∫⁻ x, ENNReal.ofReal ‖smoothPatchSignedDensity μ K R x‖ ∂ν) ≤
        ENNReal.ofReal A * μ univ ∧
      (∫⁻ x, ENNReal.ofReal (‖smoothPatchSignedDensity μ K R x‖^2) ∂ν) ≤
        ENNReal.ofReal (D * R^((Module.finrank ℝ E:ℝ)-s)) * μ univ := by
  let d : ℝ := Module.finrank ℝ E
  let n := ⌈max s d⌉₊ + 1
  have hn : max s d < (n:ℝ) := by
    dsimp [n]
    push_cast
    linarith [Nat.le_ceil (max s d)]
  have hns : s < (n:ℝ) := (le_max_left _ _).trans_lt hn
  have hnd : d < (n:ℝ) := (le_max_right _ _).trans_lt hn
  let C : ℝ := 2^n * ((Finset.Iic (n,0)).sup
      (fun m' => SchwartzMap.seminorm ℂ m'.1 m'.2) K)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hdecay : ∀ x : E, ‖K x‖ ≤ C * (1+‖x‖)^(-(n:ℝ)) := by
    intro x
    rw [mul_comm C,Real.rpow_neg (by positivity),← div_eq_inv_mul,
      le_div_iff₀' (by positivity),Real.rpow_natCast]
    simpa [C] using SchwartzMap.one_add_le_sup_seminorm_apply
      (m := (n,0)) (k := n) (n := 0) le_rfl le_rfl K x
  let L := C*B*(2:ℝ)^s/(1-(2:ℝ)^(s-(n:ℝ)))
  let A := C*(ν (ball 0 1)).toReal*(2:ℝ)^d/(1-(2:ℝ)^(d-(n:ℝ)))
  have hL : 0 ≤ L := by
    dsimp [L]
    have h := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num : 1 < (2:ℝ)) (sub_neg.mpr hns)
    exact div_nonneg (by positivity) (by linarith)
  have hA : 0 ≤ A := by
    dsimp [A]
    have h := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num : 1 < (2:ℝ)) (sub_neg.mpr hnd)
    exact div_nonneg (by positivity) (by linarith)
  refine ⟨A,L,L*A,hA,hL,mul_nonneg hL hA, fun R hR => ?_⟩
  simpa only [d,L,A,mul_assoc] using
    smoothPatch_signed_density_bounds μ ν K K.continuous R n s C B hR hs hns hnd hC hB hdecay hF

/-- The estimates are also genuine Bochner norm integrals, not just
bounds on an integral that might be undefined for a nonintegrable function. -/
theorem smoothPatch_signed_smoothing_real_l2
    (μ : Measure E) [IsFiniteMeasure μ] (ν : Measure E) [ν.IsAddHaarMeasure]
    (K : SchwartzMap E ℂ) (s B : ℝ) (hs : 0 ≤ s) (hB : 0 ≤ B)
    (hF : ∀ x : E, ∀ a : ℝ, 0 < a →
        μ (closedBall x a) ≤ ENNReal.ofReal (B*a^s)) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ R : ℝ, 0 < R →
      Integrable (smoothPatchSignedDensity μ K R) ν ∧
      Integrable (fun x => ‖smoothPatchSignedDensity μ K R x‖^2) ν ∧
      (∫ x, ‖smoothPatchSignedDensity μ K R x‖^2 ∂ν) ≤
        D * R^((Module.finrank ℝ E:ℝ)-s) * μ.real univ := by
  obtain ⟨A,L,D,hA,hL,hD,h⟩ := smoothPatch_schwartz_signed_smoothing μ ν K s B hs hB hF
  refine ⟨D,hD,fun R hR => ?_⟩
  obtain ⟨hinf,h1,h2⟩ := h R hR
  let g := smoothPatchSignedDensity μ K R
  have hg := smoothPatch_signed_density_measurable μ K K.continuous R
  have hi1 : Integrable g ν := by
    refine ⟨hg.aestronglyMeasurable, (hasFiniteIntegral_iff_norm _).mpr ?_⟩
    exact h1.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top μ _))
  have hi2 : Integrable (fun x => ‖g x‖^2) ν := by
    refine ⟨(hg.norm.pow_const 2).aestronglyMeasurable, (hasFiniteIntegral_iff_norm _).mpr ?_⟩
    simp only [Real.norm_of_nonneg (sq_nonneg _)]
    exact h2.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top μ _))
  refine ⟨hi1,hi2,?_⟩
  have ha : 0 ≤ D * R^((Module.finrank ℝ E:ℝ)-s) := by positivity
  rw [← ENNReal.ofReal_toReal (measure_ne_top μ univ),← ENNReal.ofReal_mul ha,
    ← ofReal_integral_eq_lintegral_ofReal hi2
      (Filter.Eventually.of_forall fun _ => sq_nonneg _)] at h2
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp h2

end
end Falconer
