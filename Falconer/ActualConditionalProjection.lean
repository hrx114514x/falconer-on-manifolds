import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.GeomSum
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals

/-! The Fourier-energy reduction for the second directional test. Spatial
smoothing and radial-cap frequency mass are supplied quantitatively; the
Tonelli step does not require an absolutely continuous directional law. -/

open Set Metric MeasureTheory
open scoped ENNReal BigOperators
namespace Falconer

/-- Smoothing against a nonnegative kernel transfers an annular Fourier
energy estimate to an arbitrary frequency law. The kernel's averaged mass
is the precise place where the radial-cap geometry is used. -/
theorem projection_annulus_smoothed_energy
    {E : Type*} [MeasurableSpace E]
    (ν τ : Measure E) [SFinite ν] [SFinite τ]
    (F G : E → ℝ≥0∞) (K : E × E → ℝ≥0∞)
    (hG : Measurable G) (hK : Measurable K)
    (hlocal : ∀ x, F x ≤ ∫⁻ y, K (x,y) * G y ∂τ)
    {M B : ℝ≥0∞}
    (hcap : ∀ y, (∫⁻ x, K (x,y) ∂ν) ≤ M)
    (henergy : ∫⁻ y, G y ∂τ ≤ B) :
    ∫⁻ x, F x ∂ν ≤ M * B := by
  calc
    _ ≤ ∫⁻ x, ∫⁻ y, K (x,y) * G y ∂τ ∂ν := lintegral_mono hlocal
    _ = ∫⁻ y, ∫⁻ x, K (x,y) * G y ∂ν ∂τ := by
      let f : E × E → ℝ≥0∞ := fun p => K p * G p.2
      have hf : Measurable f := hK.mul (hG.comp measurable_snd)
      exact (lintegral_prod f hf.aemeasurable).symm.trans
        (lintegral_prod_symm f hf.aemeasurable)
    _ = ∫⁻ y, (∫⁻ x, K (x,y) ∂ν) * G y ∂τ := by
      apply lintegral_congr
      intro y
      have hy : Measurable (fun x : E => K (x,y)) :=
        hK.comp (measurable_id.prodMk measurable_const)
      exact lintegral_mul_const'' _ hy.aemeasurable
    _ ≤ ∫⁻ y, M * G y ∂τ := lintegral_mono fun y => mul_le_mul_right' (hcap y) _
    _ = M * (∫⁻ y, G y ∂τ) := lintegral_const_mul _ hG
    _ ≤ M * B := mul_le_mul_left' henergy _

/-- A dyadic radial mass bound and Fourier energy bound have complementary
exponents, leaving exactly the manuscript's (d-2S). -/
theorem projection_annulus_power_product {K C b d S : ℝ}
    (_hK : 0 ≤ K) (hC : 0 ≤ C) (hb : 0 < b) :
    ENNReal.ofReal (C*b^(-S)) * ENNReal.ofReal (K*b^(d-S)) =
      ENNReal.ofReal (K*C*b^(d-2*S)) := by
  rw [← ENNReal.ofReal_mul (by positivity)]
  congr 1
  calc
    _ = K*C*(b^(-S)*b^(d-S)) := by ring
    _ = K*C*b^(d-2*S) := by rw [← Real.rpow_add hb]; congr 2; ring

/-- No dyadic logarithmic loss if the common dimension exponent is strictly
negative. -/
theorem projection_geometric_energy {q A : ℝ} (hq : 0 ≤ q) (hq' : q < 1)
    (hA : 0 ≤ A) (N : ℕ) (e : ℕ → ℝ)
    (he : ∀ j ∈ Finset.range N, e j ≤ A*q^j) :
    ∑ j ∈ Finset.range N, e j ≤ A/(1-q) := by
  calc
    _ ≤ ∑ j ∈ Finset.range N, A*q^j := Finset.sum_le_sum he
    _ = A*(∑ j ∈ Finset.range N, q^j) := by rw [Finset.mul_sum]
    _ ≤ A*(1/(1-q)) := by
      apply mul_le_mul_of_nonneg_left _ hA
      have h := geom_sum_mul q N
      apply (le_div_iff₀ (sub_pos.mpr hq')).2
      have hpow : 0 ≤ q^N := pow_nonneg hq _
      nlinarith
    _ = _ := by ring


/-- The unit-scale smoothing kernel has averaged mass bounded by frequency
ball mass, even if the frequency law is singular. -/
theorem projection_ball_kernel_energy
    {E : Type*} [PseudoMetricSpace E] [MeasurableSpace E]
    [BorelSpace E] [SecondCountableTopology E]
    (ν τ : Measure E) [SFinite ν] [SFinite τ]
    (F G : E → ℝ≥0∞) (hG : Measurable G)
    {r : ℝ} {C M B : ℝ≥0∞}
    (hlocal : ∀ x, F x ≤ C * ∫⁻ y in closedBall x r, G y ∂τ)
    (hcap : ∀ y, ν (closedBall y r) ≤ M)
    (henergy : ∫⁻ y, G y ∂τ ≤ B) :
    ∫⁻ x, F x ∂ν ≤ (C*M)*B := by
  let K : E × E → ℝ≥0∞ := fun p =>
    C * if dist p.1 p.2 ≤ r then 1 else 0
  have hs : MeasurableSet {p : E × E | dist p.1 p.2 ≤ r} :=
    (continuous_fst.dist continuous_snd).measurable measurableSet_Iic
  have hK : Measurable K :=
    measurable_const.mul (measurable_const.indicator hs)
  apply projection_annulus_smoothed_energy ν τ F G K hG hK _ _ henergy
  · intro x
    apply (hlocal x).trans_eq
    have hx : ∀ y : E, K (x,y)*G y = (closedBall x r).indicator (fun y => C*G y) y := by
      intro y
      by_cases h : y ∈ closedBall x r
      · have h' : dist x y ≤ r := by rw [dist_comm]; exact mem_closedBall.mp h
        simp [K, Set.indicator_of_mem h, h']
      · have h' : ¬ dist x y ≤ r := by simpa [mem_closedBall, dist_comm] using h
        simp [K, Set.indicator_of_not_mem h, h']
    simp_rw [hx, lintegral_indicator isClosed_closedBall.measurableSet]
    rw [lintegral_const_mul _ hG]
  · intro y
    have hy : (fun x : E => K (x,y)) = (closedBall y r).indicator (fun _ => C) := by
      funext x
      by_cases h : x ∈ closedBall y r
      · simp [K, Set.indicator_of_mem h, mem_closedBall.mp h]
      · simp [K, Set.indicator_of_not_mem h, show ¬ dist x y ≤ r from h]
    rw [hy, lintegral_indicator_const isClosed_closedBall.measurableSet]
    exact mul_le_mul_left' (hcap y) _

noncomputable def projectionSincSq (x : ℝ) : ℝ :=
  if x = 0 then 1 else (Real.sin x / x)^2

theorem projectionSincSq_nonneg (x : ℝ) : 0 ≤ projectionSincSq x := by
  unfold projectionSincSq
  split <;> positivity

/-- A positive squared-sinc kernel dominates a small projection interval.
Jordan's inequality supplies a fixed strict positive constant, including
at the removable singularity. -/
theorem projectionSincSq_lower {x : ℝ} (hx : |x| ≤ Real.pi / 2) :
    (2 / Real.pi)^2 ≤ projectionSincSq x := by
  by_cases hzero : x=0
  · rw [hzero, projectionSincSq, if_pos rfl]
    have h : 2 / Real.pi ≤ 1 := (div_le_iff₀ Real.pi_pos).2 (by simpa using Real.two_le_pi)
    nlinarith [sq_nonneg (1-2/Real.pi), mul_nonneg (show 0 ≤ 2/Real.pi by positivity)
      (show 0 ≤ 1-2/Real.pi by linarith)]
  · rw [projectionSincSq, if_neg hzero]
    have hf : 2/Real.pi ≤ |Real.sin x / x| := by
      rw [abs_div]
      exact (le_div_iff₀ (abs_pos.mpr hzero)).2 (Real.mul_abs_le_abs_sin hx)
    simpa only [sq_abs] using (pow_le_pow_left₀ (by positivity : 0 ≤ 2/Real.pi) hf 2)

/-- Integration of the majorant is an honest upper bound on pair mass,
with no need for a non-atomic endpoint law. -/
theorem projection_event_mass_le_sinc_integral
    {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (u : X → ℝ) (hu : Measurable u) :
    ENNReal.ofReal ((2/Real.pi)^2) * μ {x | |u x| ≤ Real.pi/2} ≤
      ∫⁻ x, ENNReal.ofReal (projectionSincSq (u x)) ∂μ := by
  let D : Set X := {x | |u x| ≤ Real.pi/2}
  have hD : MeasurableSet D := (continuous_abs.measurable.comp hu) measurableSet_Iic
  rw [← lintegral_indicator_const hD]
  apply lintegral_mono
  intro x
  by_cases h : x ∈ D
  · rw [Set.indicator_of_mem h]
    exact ENNReal.ofReal_le_ofReal (projectionSincSq_lower h)
  · rw [Set.indicator_of_not_mem h]
    exact zero_le _


/-- Exact compactly supported triangular Fourier representation, with
no Fourier inversion assumption and with the zero frequency included. -/
theorem projectionSincSq_triangular (x : ℝ) :
    projectionSincSq x = 2 * ∫ r in (0:ℝ)..1, (1-r) * Real.cos (2*x*r) := by
  by_cases hx : x = 0
  · subst x
    rw [projectionSincSq, if_pos rfl]
    simp only [mul_zero, zero_mul, Real.cos_zero, mul_one]
    rw [intervalIntegral.integral_sub (by apply Continuous.intervalIntegrable; fun_prop) (by apply Continuous.intervalIntegrable; fun_prop)]
    norm_num
  · rw [projectionSincSq, if_neg hx]
    let f : ℝ → ℝ := fun r =>
      (1-r)*Real.sin (2*x*r)/(2*x) - Real.cos (2*x*r)/(2*x)^2
    have hd (r : ℝ) : HasDerivAt f ((1-r)*Real.cos (2*x*r)) r := by
      have hlin : HasDerivAt (fun r : ℝ => 2*x*r) (2*x) r := by
        convert (hasDerivAt_id r).const_mul (2*x) using 1; simp
      have hs := (Real.hasDerivAt_sin (2*x*r)).comp r hlin
      have hc := (Real.hasDerivAt_cos (2*x*r)).comp r hlin
      have hdiff := (((hasDerivAt_const r 1).sub (hasDerivAt_id r)).mul hs).div_const (2*x)
      convert hdiff.sub (hc.div_const ((2*x)^2)) using 1
      field_simp
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => hd r) (by apply Continuous.intervalIntegrable; fun_prop)]
    dsimp [f]
    simp only [sub_self, zero_mul, zero_div, zero_sub, mul_one, mul_zero,
      Real.sin_zero, Real.cos_zero]
    rw [Real.cos_two_mul]
    field_simp
    nlinarith [Real.sin_sq_add_cos_sq x]


/-- Squared Fourier modulus in real coordinates is the pair cosine
integral. Works equally for atomic and non-atomic finite measures. -/
theorem projection_pair_cos_energy
    {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsFiniteMeasure μ]
    (u : X → ℝ) (hu : Measurable u) (r : ℝ) :
    (∫ p : X × X, Real.cos (r * (u p.1 - u p.2)) ∂μ.prod μ) =
      (∫ x, Real.cos (r*u x) ∂μ)^2 + (∫ x, Real.sin (r*u x) ∂μ)^2 := by
  let c := fun x : X => Real.cos (r*u x)
  let s := fun x : X => Real.sin (r*u x)
  have hc : Measurable c := Real.continuous_cos.measurable.comp (measurable_const.mul hu)
  have hs : Measurable s := Real.continuous_sin.measurable.comp (measurable_const.mul hu)
  have hci : Integrable (fun p : X × X => c p.1 * c p.2) (μ.prod μ) := by
    apply (integrable_const (1:ℝ)).mono' ((hc.comp measurable_fst).mul
      (hc.comp measurable_snd)).aestronglyMeasurable
    filter_upwards [] with p
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
    exact mul_le_one₀ (Real.abs_cos_le_one _) (abs_nonneg _) (Real.abs_cos_le_one _)
  have hsi : Integrable (fun p : X × X => s p.1 * s p.2) (μ.prod μ) := by
    apply (integrable_const (1:ℝ)).mono' ((hs.comp measurable_fst).mul
      (hs.comp measurable_snd)).aestronglyMeasurable
    filter_upwards [] with p
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
    exact mul_le_one₀ (Real.abs_sin_le_one _) (abs_nonneg _) (Real.abs_sin_le_one _)
  calc
    _ = ∫ p : X × X, c p.1*c p.2 + s p.1*s p.2 ∂μ.prod μ := by
      apply integral_congr_ae
      filter_upwards [] with p
      rw [mul_sub, Real.cos_sub]
    _ = _ := by
      rw [integral_add hci hsi, integral_prod_mul c c, integral_prod_mul s s]
      simp [pow_two,c,s]


/-- The actual squared-sinc pair integral equals the compact radial
Fourier-energy average. This holds for any finite conditional measure. -/
theorem projection_pair_sinc_energy
    {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsFiniteMeasure μ]
    (u : X → ℝ) (hu : Measurable u) (H : ℝ) :
    (∫ p : X × X, projectionSincSq (H*(u p.1-u p.2)) ∂μ.prod μ) =
      2 * ∫ r in (0:ℝ)..1, (1-r) *
       ((∫ x, Real.cos ((2*H*r)*u x) ∂μ)^2 +
         (∫ x, Real.sin ((2*H*r)*u x) ∂μ)^2) := by
  let τ : Measure ℝ := volume.restrict (Ioc 0 1)
  haveI : IsFiniteMeasure τ := ⟨by simp [τ]⟩
  let f : (X × X) → ℝ → ℝ := fun p r =>
    (1-r) * Real.cos ((2*H*r)*(u p.1-u p.2))
  have hf : Measurable (Function.uncurry f) := by
    unfold Function.uncurry f
    exact (measurable_const.sub measurable_snd).mul <|
      Real.continuous_cos.measurable.comp <|
      (measurable_const.mul measurable_snd).mul
        ((hu.comp measurable_fst.fst).sub (hu.comp measurable_fst.snd))
  have hi : Integrable (Function.uncurry f) ((μ.prod μ).prod τ) := by
    apply (integrable_const (1:ℝ)).mono' hf.aestronglyMeasurable
    have hr := ae_restrict_mem (μ := volume) (s := Ioc (0:ℝ) 1) measurableSet_Ioc
    have hr' : ∀ᵐ p : (X × X) × ℝ ∂(μ.prod μ).prod τ, p.2 ∈ Ioc (0:ℝ) 1 :=
      (Measure.ae_prod_iff_ae_ae (measurableSet_Ioc.preimage measurable_snd)).2 (Filter.Eventually.of_forall fun _ => hr)
    filter_upwards [hr'] with p hp
    unfold Function.uncurry f
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by linarith [hp.2])]
    exact mul_le_one₀ (by linarith [hp.1]) (abs_nonneg _) (Real.abs_cos_le_one _)
  calc
    _ = ∫ p : X × X, 2 * (∫ r, f p r ∂τ) ∂μ.prod μ := by
      apply integral_congr_ae
      filter_upwards [] with p
      rw [projectionSincSq_triangular, intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1)]
      congr 1
      apply integral_congr_ae
      filter_upwards [] with r
      dsimp [f]
      congr 2
      ring
    _ = 2 * ∫ r, ∫ p : X × X, f p r ∂μ.prod μ ∂τ := by
      rw [integral_const_mul, integral_integral_swap hi]
    _ = _ := by
      rw [intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1)]
      congr 1
      apply integral_congr_ae
      filter_upwards [] with r
      dsimp [f]
      rw [integral_const_mul, projection_pair_cos_energy μ u hu]


theorem measurable_projectionSincSq : Measurable projectionSincSq := by
  unfold projectionSincSq
  exact measurable_const.piecewise (isClosed_singleton.measurableSet) <|
    (Real.continuous_sin.measurable.div measurable_id).pow_const _

theorem projectionSincSq_le_one (x : ℝ) : projectionSincSq x ≤ 1 := by
  by_cases hx : x=0
  · simp [projectionSincSq,hx]
  · rw [projectionSincSq, if_neg hx]
    have hb : |Real.sin x / x| ≤ 1 := by
      rw [abs_div, div_le_iff₀ (abs_pos.mpr hx), one_mul]
      exact Real.abs_sin_le_abs
    simpa only [sq_abs, one_pow] using
      (pow_le_pow_left₀ (abs_nonneg (Real.sin x/x)) hb 2)

/-- An actual pair-projection event is bounded by its triangular radial
Fourier-energy average. The radial integration range is compact; changing
variables by scale H gives the usual inverse-scale cost. -/
theorem projection_pair_event_fourier
    {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsFiniteMeasure μ]
    (u : X → ℝ) (hu : Measurable u) (H : ℝ) :
    ENNReal.ofReal ((2/Real.pi)^2) * (μ.prod μ)
      {p : X × X | |H*(u p.1-u p.2)| ≤ Real.pi/2} ≤
    ENNReal.ofReal (2 * ∫ r in (0:ℝ)..1, (1-r) *
       ((∫ x, Real.cos ((2*H*r)*u x) ∂μ)^2 +
         (∫ x, Real.sin ((2*H*r)*u x) ∂μ)^2)) := by
  let v := fun p : X × X => H*(u p.1-u p.2)
  have hv : Measurable v := measurable_const.mul <|
    (hu.comp measurable_fst).sub (hu.comp measurable_snd)
  have hi : Integrable (fun p => projectionSincSq (v p)) (μ.prod μ) := by
    apply (integrable_const (1:ℝ)).mono'
      (measurable_projectionSincSq.comp hv).aestronglyMeasurable
    filter_upwards [] with p
    change ‖projectionSincSq (v p)‖ ≤ 1
    rw [Real.norm_eq_abs, abs_of_nonneg (projectionSincSq_nonneg _)]
    exact projectionSincSq_le_one _
  have hn : 0 ≤ᵐ[μ.prod μ] fun p => projectionSincSq (v p) :=
    Filter.Eventually.of_forall fun _ => projectionSincSq_nonneg _
  refine (projection_event_mass_le_sinc_integral (μ.prod μ) v hv).trans_eq ?_
  rw [← ofReal_integral_eq_lintegral_ofReal hi hn]
  exact congrArg ENNReal.ofReal (projection_pair_sinc_energy μ u hu H)


/-- The compact triangular average pays one inverse frequency scale.
No pointwise Fourier decay is assumed. -/
theorem projection_triangular_scale_bound (E : ℝ → ℝ) {H : ℝ} (hH : 0 < H)
    (hE : ∀ r, 0 ≤ E r) (hi : IntervalIntegrable E volume 0 (2*H)) :
    2 * (∫ r in (0:ℝ)..1, (1-r)*E (2*H*r)) ≤
      H⁻¹ * ∫ r in (0:ℝ)..(2*H), E r := by
  have h2 : 2*H ≠ 0 := by positivity
  have hi' : IntervalIntegrable (fun r => E (2*H*r)) volume 0 1 := by
    simpa [h2] using hi.comp_mul_left (2*H)
  have hi'' : IntervalIntegrable (fun r => (1-r)*E (2*H*r)) volume 0 1 := by
    simpa only [mul_comm] using hi'.mul_continuousOn (show ContinuousOn (fun r : ℝ => 1-r)
       (uIcc 0 1) by fun_prop)
  calc
    _ ≤ 2 * (∫ r in (0:ℝ)..1, E (2*H*r)) := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      apply intervalIntegral.integral_mono_on (by norm_num) hi'' hi'
      intro r hr
      exact mul_le_of_le_one_left (hE _) (by linarith [hr.1])
    _ = _ := by
      rw [intervalIntegral.integral_comp_mul_left (f := E) h2]
      simp only [mul_zero, mul_one, smul_eq_mul]
      field_simp
      ring


/-- Final conditional second-test estimate at one direction. Only the radial
Fourier energy survives; angular averaging and shell bounds can now be
applied without modifying the pair-projection event. -/
theorem projection_pair_event_radial_energy
    {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsFiniteMeasure μ]
    (u : X → ℝ) (hu : Measurable u) {H : ℝ} (hH : 0 < H)
    (hi : IntervalIntegrable (fun r =>
         (∫ x, Real.cos (r*u x) ∂μ)^2 + (∫ x, Real.sin (r*u x) ∂μ)^2)
       volume 0 (2*H)) :
    ENNReal.ofReal ((2/Real.pi)^2) * (μ.prod μ)
      {p : X × X | |H*(u p.1-u p.2)| ≤ Real.pi/2} ≤
    ENNReal.ofReal (H⁻¹ * ∫ r in (0:ℝ)..(2*H),
       ((∫ x, Real.cos (r*u x) ∂μ)^2 + (∫ x, Real.sin (r*u x) ∂μ)^2)) := by
  apply (projection_pair_event_fourier μ u hu H).trans
  apply ENNReal.ofReal_le_ofReal
  exact projection_triangular_scale_bound _ hH (fun _ => by positivity) hi

end Falconer
