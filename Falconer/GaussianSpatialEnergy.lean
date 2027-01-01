import Falconer.ProjectionDirectionMean
import Falconer.GaussianFrostmanBound
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform

/-! Gaussian energy of an actual finite spatial law; the cosine convention
agrees with the original projection energy. No density or Plancherel
hypothesis is used. -/
open MeasureTheory Set
open scoped InnerProductSpace
namespace Falconer
noncomputable section
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

def spatialProjectionEnergy (μ : Measure V) (v : V) : ℝ :=
  projectionRealEnergy μ (fun z => ⟪v,z⟫_ℝ) 1

theorem spatialProjectionEnergy_nonneg (μ : Measure V) (v : V) :
    0 ≤ spatialProjectionEnergy μ v := projectionRealEnergy_nonneg _ _ _

theorem spatialProjectionEnergy_pair (μ : Measure V) [IsFiniteMeasure μ] (v : V) :
    spatialProjectionEnergy μ v = ∫ p : V × V, Real.cos ⟪p.1-p.2,v⟫_ℝ ∂μ.prod μ := by
  unfold spatialProjectionEnergy projectionRealEnergy
  rw [← projection_pair_cos_energy μ (fun z => ⟪v,z⟫_ℝ)
    (continuous_const.inner continuous_id).measurable 1]
  congr 1
  funext p
  rw [one_mul,inner_sub_left,real_inner_comm p.1 v,real_inner_comm p.2 v]

theorem gaussian_real_integrable {b : ℝ} (hb : 0 < b) :
    Integrable (fun v : V => Real.exp (-b*‖v‖^2)) := by
  have h := GaussianFourier.integrable_cexp_neg_mul_sq_norm_add
    (b := (b:ℂ)) (by simpa using hb) 0 (0:V)
  have h' := h.norm
  simpa [Complex.norm_exp, Complex.mul_re, Complex.neg_re,pow_two] using h'

theorem gaussian_cos_integral {b : ℝ} (hb : 0 < b) (w : V) :
    (∫ v : V, Real.exp (-b*‖v‖^2)*Real.cos ⟪w,v⟫_ℝ) =
    (Real.pi/b)^(Module.finrank ℝ V / 2:ℝ) * Real.exp (-‖w‖^2/(4*b)) := by
  let f : V → ℂ := fun v => Complex.exp (-(b:ℂ)*‖v‖^2 + Complex.I*⟪w,v⟫_ℝ)
  have hi : Integrable f := GaussianFourier.integrable_cexp_neg_mul_sq_norm_add
    (by simpa using hb) Complex.I w
  have he := GaussianFourier.integral_cexp_neg_mul_sq_norm_add
    (b := (b:ℂ)) (by simpa using hb) Complex.I w
  change (∫ v, f v) = _ at he
  have hr : ∀ v, (f v).re = Real.exp (-b*‖v‖^2)*Real.cos ⟪w,v⟫_ℝ := by
    intro v
    simp [f,Complex.exp_re,Complex.mul_re,Complex.mul_im,pow_two]
  simp_rw [← hr]
  change (∫ v, Complex.reCLM (f v)) = _
  rw [Complex.reCLM.integral_comp_comm hi]
  change (∫ v, f v).re = _
  rw [he]
  have hbase : (0:ℝ) ≤ Real.pi/b := by positivity
  have hp : ((Real.pi:ℂ)/(b:ℂ)) ^ ((Module.finrank ℝ V:ℂ)/2) =
      (((Real.pi/b)^(Module.finrank ℝ V / 2:ℝ):ℝ):ℂ) := by
    rw [← Complex.ofReal_div]
    simpa only [Complex.ofReal_div,Complex.ofReal_natCast,Complex.ofReal_ofNat] using
      (Complex.ofReal_cpow hbase (Module.finrank ℝ V / 2 : ℝ)).symm
  rw [hp,Complex.I_sq]
  have hex : (-1:ℂ)*‖w‖^2/(4*(b:ℂ)) = ((-‖w‖^2/(4*b):ℝ):ℂ) := by push_cast; ring
  rw [hex, ← Complex.ofReal_exp, ← Complex.ofReal_mul, Complex.ofReal_re]

/-- Fubini on the actual pair law and Lebesgue Gaussian. -/
theorem gaussian_spatial_energy_identity (μ : Measure V) [IsFiniteMeasure μ]
    {b : ℝ} (hb : 0 < b) :
    (∫ v : V, Real.exp (-b*‖v‖^2)*spatialProjectionEnergy μ v) =
    (Real.pi/b)^(Module.finrank ℝ V / 2:ℝ) *
      ∫ p : V × V, Real.exp (-‖p.1-p.2‖^2/(4*b)) ∂μ.prod μ := by
  let F : V → V × V → ℝ := fun v p => Real.exp (-b*‖v‖^2)*Real.cos ⟪p.1-p.2,v⟫_ℝ
  have hF : Continuous (Function.uncurry F) := by
    unfold F Function.uncurry
    fun_prop
  have hi : Integrable (Function.uncurry F) (volume.prod (μ.prod μ)) := by
    apply ((gaussian_real_integrable (V:=V) hb).mul_prod
        (integrable_const (1:ℝ) : Integrable _ (μ.prod μ))).mono'
      hF.aestronglyMeasurable
    filter_upwards [] with q
    change ‖Real.exp (-b*‖q.1‖^2)*Real.cos ⟪q.2.1-q.2.2,q.1⟫_ℝ‖ ≤ _
    rw [Real.norm_eq_abs,abs_mul,abs_of_pos (Real.exp_pos _),mul_one]
    exact mul_le_of_le_one_right (Real.exp_pos _).le (Real.abs_cos_le_one _)
  calc
    _ = ∫ v : V, ∫ p : V × V, F v p ∂μ.prod μ := by
      apply integral_congr_ae
      filter_upwards [] with v
      rw [spatialProjectionEnergy_pair, ← integral_const_mul]
    _ = ∫ p : V × V, (∫ v : V, F v p) ∂μ.prod μ := integral_integral_swap hi
    _ = _ := by
      simp_rw [F, gaussian_cos_integral hb,integral_const_mul]


theorem spatialProjectionEnergy_measurable (μ : Measure V) [IsFiniteMeasure μ] :
    Measurable (spatialProjectionEnergy μ) := by
  rw [show spatialProjectionEnergy μ = fun v => ∫ p : V × V, Real.cos ⟪p.1-p.2,v⟫_ℝ ∂μ.prod μ from funext (spatialProjectionEnergy_pair μ)]
  have h : Continuous (fun q : V × (V × V) =>
    Real.cos ⟪q.2.1-q.2.2,q.1⟫_ℝ) := by fun_prop
  exact h.measurable.stronglyMeasurable.integral_prod_right'.measurable

theorem spatialProjectionEnergy_mass_bound (μ : Measure V) [IsFiniteMeasure μ] (v : V) :
    spatialProjectionEnergy μ v ≤ (μ.real univ)^2 :=
  projectionRealEnergy_le_mass_sq μ _ (continuous_const.inner continuous_id).measurable 1

theorem spatialProjectionEnergy_integrableOn_ball (μ : Measure V) [IsFiniteMeasure μ] (r : ℝ) :
    IntegrableOn (spatialProjectionEnergy μ) (Metric.closedBall 0 r) := by
  letI : IsFiniteMeasure (volume.restrict (Metric.closedBall (0:V) r)) := ⟨by
    rw [Measure.restrict_apply MeasurableSet.univ,univ_inter]
    exact (isCompact_closedBall (0:V) r).measure_lt_top⟩
  apply (integrable_const ((μ.real univ)^2)).mono'
    (spatialProjectionEnergy_measurable μ).aestronglyMeasurable
  filter_upwards [] with v
  rw [Real.norm_eq_abs,abs_of_nonneg (spatialProjectionEnergy_nonneg μ v)]
  exact spatialProjectionEnergy_mass_bound μ v

theorem gaussian_weighted_energy_integrable (μ : Measure V) [IsFiniteMeasure μ]
    {b : ℝ} (hb : 0 < b) :
    Integrable (fun v => Real.exp (-b*‖v‖^2)*spatialProjectionEnergy μ v) := by
  apply ((gaussian_real_integrable (V:=V) hb).mul_const ((μ.real univ)^2)).mono'
    ((Real.continuous_exp.measurable.comp ((measurable_const.mul
      (continuous_norm.measurable.pow_const 2)))).mul (spatialProjectionEnergy_measurable μ)).aestronglyMeasurable
  filter_upwards [] with v
  change ‖Real.exp (-b*‖v‖^2)*spatialProjectionEnergy μ v‖ ≤ _
  rw [norm_mul,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),
    Real.norm_eq_abs,abs_of_nonneg (spatialProjectionEnergy_nonneg μ v)]
  exact mul_le_mul_of_nonneg_left (spatialProjectionEnergy_mass_bound μ v) (Real.exp_pos _).le

/-- Actual local ball energy dominated by the positive Gaussian pair
    at inverse-square frequency scale. -/
theorem gaussian_spatial_energy_ball (μ : Measure V) [IsFiniteMeasure μ]
    {B : ℝ} (hB : 0 < B) :
    (∫ v in Metric.closedBall (0:V) (4*B), spatialProjectionEnergy μ v) ≤
    Real.exp 16 * ((Real.pi / (B⁻¹)^2)^(Module.finrank ℝ V / 2:ℝ) *
      ∫ p : V × V, Real.exp (-‖p.1-p.2‖^2/(4*(B⁻¹)^2)) ∂μ.prod μ) := by
  let b := (B⁻¹)^2
  have hb : 0 < b := by dsimp [b]; positivity
  let F := fun v : V => Real.exp (-b*‖v‖^2)*spatialProjectionEnergy μ v
  have hi : Integrable F := gaussian_weighted_energy_integrable μ hb
  have hpoint (v : V) (hv : v ∈ Metric.closedBall (0:V) (4*B)) :
      spatialProjectionEnergy μ v ≤ Real.exp 16*F v := by
    rw [Metric.mem_closedBall,dist_zero_right] at hv
    have hs : b*‖v‖^2 ≤ 16 := by
      have hs' := pow_le_pow_left₀ (norm_nonneg v) hv 2
      have h := mul_le_mul_of_nonneg_left hs' hb.le
      have hEq : b*(4*B)^2 = 16 := by dsimp [b]; field_simp; ring
      rwa [hEq] at h
    have h : 1 ≤ Real.exp 16 * Real.exp (-b*‖v‖^2) := by
      rw [← Real.exp_add, ← Real.exp_zero]
      exact Real.exp_le_exp.mpr (by linarith)
    dsimp [F]
    rw [← mul_assoc]
    exact le_mul_of_one_le_left (spatialProjectionEnergy_nonneg μ _) h
  calc
    _ ≤ ∫ v in Metric.closedBall (0:V) (4*B), Real.exp 16*F v :=
      setIntegral_mono_on (spatialProjectionEnergy_integrableOn_ball μ _)
        (hi.const_mul _).integrableOn Metric.isClosed_closedBall.measurableSet hpoint
    _ = Real.exp 16 * ∫ v in Metric.closedBall (0:V) (4*B), F v := by rw [integral_const_mul]
    _ ≤ Real.exp 16 * ∫ v, F v :=
      mul_le_mul_of_nonneg_left (setIntegral_le_integral hi
        (Filter.Eventually.of_forall fun v => mul_nonneg (Real.exp_pos _).le
          (spatialProjectionEnergy_nonneg μ v))) (Real.exp_pos _).le
    _ = _ := by rw [show (∫ v, F v) = _ from gaussian_spatial_energy_identity μ hb]


theorem spatialProjectionEnergy_frostman_ball {S : ℝ} (hS : 0 ≤ S) :
    ∃ C ≥ (0:ℝ), ∀ (μ : Measure V) [IsFiniteMeasure μ] {H B K : ℝ},
      1 ≤ B → B ≤ H → 1 ≤ K → μ univ ≤ 1 →
      (∀ x : V, ∀ r : ℝ, H⁻¹ ≤ r → r ≤ 1 →
        μ (Metric.closedBall x r) ≤ ENNReal.ofReal (K*r^S)) →
      (∫⁻ v in Metric.closedBall (0:V) (4*B), ENNReal.ofReal (spatialProjectionEnergy μ v)) ≤
        ENNReal.ofReal (C*K*B^((Module.finrank ℝ V:ℝ)-S)) := by
  obtain ⟨C,hC,h⟩ := gaussian_frostman_scaled_prod (X:=V)
    (c:=1/4) (s:=S) (d:=(Module.finrank ℝ V:ℝ)) (by norm_num) hS
  let A := Real.exp 16 * Real.pi^(Module.finrank ℝ V / 2:ℝ)
  have hA : 0 ≤ A := by dsimp [A]; positivity
  refine ⟨A*C,mul_nonneg hA hC,?_⟩
  intro μ _ H B K hB hBH hK hμ hF
  have hBp : 0 < B := zero_lt_one.trans_le hB
  have hgauss := gaussian_spatial_energy_ball μ hBp
  let d : ℝ := Module.finrank ℝ V
  have hconst : (Real.pi / (B⁻¹)^2)^(d/2) = Real.pi^(d/2)*B^d := by
    rw [show Real.pi / (B⁻¹)^2 = Real.pi*B^2 by field_simp]
    rw [Real.mul_rpow Real.pi_pos.le (by positivity),← Real.rpow_natCast B 2,← Real.rpow_mul hBp.le]
    congr 1
    ring
  have hexp (p : V × V) : -‖p.1-p.2‖^2/(4*(B⁻¹)^2) =
      -(1/4:ℝ)*(B*dist p.1 p.2)^2 := by rw [dist_eq_norm]; field_simp; ring
  let G := fun p : V × V => Real.exp (-(1/4:ℝ)*(B*dist p.1 p.2)^2)
  have hGi : Integrable G (μ.prod μ) := by
    apply (integrable_const (1:ℝ)).mono' (show Continuous G by unfold G; fun_prop).aestronglyMeasurable
    filter_upwards [] with p
    rw [Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
    apply Real.exp_le_one_iff.mpr
    dsimp [G]
    nlinarith [sq_nonneg (B*dist p.1 p.2)]
  rw [← ofReal_integral_eq_lintegral_ofReal (spatialProjectionEnergy_integrableOn_ball μ _)
      (Filter.Eventually.of_forall (spatialProjectionEnergy_nonneg μ))]
  apply (ENNReal.ofReal_le_ofReal hgauss).trans
  simp_rw [hexp]
  change ENNReal.ofReal (Real.exp 16 * ((Real.pi / (B⁻¹)^2)^(d/2) *
      ∫ p, G p ∂μ.prod μ)) ≤ _
  rw [hconst,← mul_assoc,← mul_assoc]
  change ENNReal.ofReal (A * B^d * (∫ p, G p ∂μ.prod μ)) ≤ _
  rw [ENNReal.ofReal_mul (mul_nonneg hA (by positivity)),ENNReal.ofReal_mul hA,
    ofReal_integral_eq_lintegral_ofReal hGi (Filter.Eventually.of_forall fun p => (Real.exp_pos _).le),
    mul_assoc]
  refine (mul_le_mul_left' (h μ hB hBH hK hμ hF) _).trans_eq ?_
  rw [← ENNReal.ofReal_mul hA]
  congr 1
  ring


end
end Falconer
