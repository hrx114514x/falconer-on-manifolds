import Falconer.IntegratedEdgeKernel
import Falconer.SmoothPatchSchur
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! Actual adjoint composition for bounded measurable amplitudes on
finite restricted measures. The oscillation in the output variable
is integrated before taking the absolute value. -/
open MeasureTheory Filter
open scoped ENNReal ComplexConjugate
namespace Falconer
variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

noncomputable def smoothPatchOperator (μ : Measure X) (A : Y × X → ℂ)
    (f : X → ℂ) (v : Y) : ℂ :=
  ∫ u, A (v,u) * f u ∂μ

noncomputable def smoothPatchAdjointKernel (ν : Measure Y) (A : Y × X → ℂ)
    (p : X × X) : ℂ :=
  ∫ v, A (v,p.1) * conj (A (v,p.2)) ∂ν

theorem smoothPatch_operator_measurable (μ : Measure X) [SFinite μ]
    (A : Y × X → ℂ) (hA : Measurable A) (f : X → ℂ) (hf : Measurable f) :
    Measurable (smoothPatchOperator μ A f) :=
  (hA.mul (hf.comp measurable_snd)).stronglyMeasurable.integral_prod_right'.measurable

theorem smoothPatch_adjointKernel_measurable (ν : Measure Y) [SFinite ν]
    (A : Y × X → ℂ) (hA : Measurable A) :
    Measurable (smoothPatchAdjointKernel ν A) := by
  have hF : Measurable (fun p : (X × X) × Y => A (p.2,p.1.1) *
    conj (A (p.2,p.1.2))) :=
    (hA.comp (measurable_snd.prodMk measurable_fst.fst)).mul
      (Complex.continuous_conj.measurable.comp (hA.comp (measurable_snd.prodMk measurable_fst.snd)))
  exact hF.stronglyMeasurable.integral_prod_right'.measurable

/-- Exact complex adjoint-square identity with finite-measure,
boundedness assumptions discharging the joint Fubini hypothesis. -/
theorem smoothPatch_adjoint_identity
    (μ : Measure X) (ν : Measure Y) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (A : Y × X → ℂ) (hA : Measurable A) (f : X → ℂ) (hf : Measurable f)
    (M B : ℝ) (hM : 0 ≤ M) (hB : 0 ≤ B)
    (hAb : ∀ q, ‖A q‖ ≤ M) (hfb : ∀ u, ‖f u‖ ≤ B) :
    (∫ v, smoothPatchOperator μ A f v * conj (smoothPatchOperator μ A f v) ∂ν) =
      ∫ p, smoothPatchAdjointKernel ν A p * (f p.1 * conj (f p.2)) ∂(μ.prod μ) := by
  let F := fun v u => A (v,u) * f u
  have hF : Measurable (fun q : Y × (X × X) => F q.1 q.2.1 * conj (F q.1 q.2.2)) :=
    ((hA.comp (measurable_fst.prodMk measurable_snd.fst)).mul (hf.comp measurable_snd.fst)).mul
      (Complex.continuous_conj.measurable.comp
        ((hA.comp (measurable_fst.prodMk measurable_snd.snd)).mul (hf.comp measurable_snd.snd)))
  have hb (v : Y) (u : X) : ‖F v u‖ ≤ M*B := by
    rw [norm_mul]
    exact mul_le_mul (hAb _) (hfb _) (norm_nonneg _) hM
  have hi : Integrable (fun q : Y × (X × X) => (1:ℂ) *
    (F q.1 q.2.1 * conj (F q.1 q.2.2))) (ν.prod (μ.prod μ)) := by
    apply (integrable_const ((M*B)*(M*B))).mono'
    · exact (measurable_const.mul hF).aestronglyMeasurable
    · filter_upwards with q
      rw [one_mul,norm_mul,Complex.norm_conj]
      exact mul_le_mul (hb _ _) (hb _ _) (norm_nonneg _) (mul_nonneg hM hB)
  have h := integral_weighted_pair_eq_swap ν μ μ (fun _ => 1) F F hi
  change (∫ v, smoothPatchOperator μ A f v * conj (smoothPatchOperator μ A f v) ∂ν) = _
  simp only [one_mul] at h
  rw [show (∫ v, smoothPatchOperator μ A f v * conj (smoothPatchOperator μ A f v) ∂ν) =
    ∫ v, (∫ u, F v u ∂μ) * conj (∫ u, F v u ∂μ) ∂ν by rfl, h]
  apply integral_congr_ae
  filter_upwards with p
  unfold smoothPatchAdjointKernel
  rw [← integral_mul_const]
  apply integral_congr_ae
  filter_upwards with v
  simp only [F,map_mul]
  ring

/-- The squared scalar norm of the actual integral operator is controlled
by the positive absolute adjoint kernel pairing. -/
theorem smoothPatch_adjoint_positive
    (μ : Measure X) (ν : Measure Y) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (A : Y × X → ℂ) (hA : Measurable A) (f : X → ℂ) (hf : Measurable f)
    (M B : ℝ) (hM : 0 ≤ M) (hB : 0 ≤ B)
    (hAb : ∀ q, ‖A q‖ ≤ M) (hfb : ∀ u, ‖f u‖ ≤ B) :
    (∫⁻ v, ENNReal.ofReal (‖smoothPatchOperator μ A f v‖^2) ∂ν) ≤
      ∫⁻ p, ENNReal.ofReal ‖smoothPatchAdjointKernel ν A p‖ *
        ENNReal.ofReal (‖f p.1‖ * ‖f p.2‖) ∂(μ.prod μ) := by
  let T := smoothPatchOperator μ A f
  let K := smoothPatchAdjointKernel ν A
  have hT := smoothPatch_operator_measurable μ A hA f hf
  have hK := smoothPatch_adjointKernel_measurable ν A hA
  have htt (v : Y) : ‖T v‖ ≤ (M*B)*μ.real Set.univ := by
    apply norm_integral_le_of_norm_le_const
    filter_upwards with u
    rw [norm_mul]
    exact mul_le_mul (hAb _) (hfb _) (norm_nonneg _) hM
  have hti : Integrable (fun v => ‖T v‖^2) ν := by
    apply (integrable_const (((M*B)*μ.real Set.univ)^2)).mono'
      (hT.norm.pow_const 2).aestronglyMeasurable
    filter_upwards with v
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) (htt v) 2
  have hbb (p : X × X) : ‖K p‖ ≤ (M*M)*ν.real Set.univ := by
    apply norm_integral_le_of_norm_le_const
    filter_upwards with v
    rw [norm_mul,Complex.norm_conj]
    exact mul_le_mul (hAb _) (hAb _) (norm_nonneg _) hM
  let J := fun p : X × X => K p * (f p.1 * conj (f p.2))
  have hJ : Measurable J := hK.mul ((hf.comp measurable_fst).mul
    (Complex.continuous_conj.measurable.comp (hf.comp measurable_snd)))
  have hji : Integrable J (μ.prod μ) := by
    apply (integrable_const (((M*M)*ν.real Set.univ)*(B*B))).mono' hJ.aestronglyMeasurable
    filter_upwards with p
    dsimp [J]
    rw [norm_mul,norm_mul,Complex.norm_conj]
    exact mul_le_mul (hbb p) (mul_le_mul (hfb _) (hfb _) (norm_nonneg _) hB)
      (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (by positivity)
  have hid := smoothPatch_adjoint_identity μ ν A hA f hf M B hM hB hAb hfb
  have he : (∫ v, T v * conj (T v) ∂ν) = ((∫ v, ‖T v‖^2 ∂ν : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]
    apply integral_congr_ae
    filter_upwards with v
    rw [Complex.mul_conj,Complex.sq_norm]
  change (∫⁻ v, ENNReal.ofReal (‖T v‖^2) ∂ν) ≤ _
  rw [← ofReal_integral_eq_lintegral_ofReal hti (Eventually.of_forall (fun _ => sq_nonneg _))]
  have hreal : (∫ v, ‖T v‖^2 ∂ν) ≤ ∫ p, ‖J p‖ ∂(μ.prod μ) := by
    have hj := norm_integral_le_integral_norm J (μ := μ.prod μ)
    change (∫ v, T v * conj (T v) ∂ν) = ∫ p, J p ∂(μ.prod μ) at hid
    rw [← hid, he, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (integral_nonneg (fun _ => sq_nonneg _))] at hj
    exact hj
  apply (ENNReal.ofReal_le_ofReal hreal).trans
  rw [ofReal_integral_eq_lintegral_ofReal hji.norm (Eventually.of_forall (fun _ => norm_nonneg _))]
  apply lintegral_mono
  intro p
  dsimp [J,K]
  rw [norm_mul,norm_mul,Complex.norm_conj,ENNReal.ofReal_mul (norm_nonneg _)]

/-- Conditional row and column bounds on the actual integrated kernel
give the L² estimate for the actual operator on bounded measurable
inputs, with no assumed adjoint-composition identity. -/
theorem smoothPatch_adjoint_schur
    (μ : Measure X) (ν : Measure Y) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (A : Y × X → ℂ) (hA : Measurable A) (f : X → ℂ) (hf : Measurable f)
    (M B : ℝ) (hM : 0 ≤ M) (hB : 0 ≤ B)
    (hAb : ∀ q, ‖A q‖ ≤ M) (hfb : ∀ u, ‖f u‖ ≤ B) (C : ℝ≥0∞)
    (hrow : ∀ x, ∫⁻ y, ENNReal.ofReal ‖smoothPatchAdjointKernel ν A (x,y)‖ ∂μ ≤ C)
    (hcol : ∀ y, ∫⁻ x, ENNReal.ofReal ‖smoothPatchAdjointKernel ν A (x,y)‖ ∂μ ≤ C) :
    (∫⁻ v, ENNReal.ofReal (‖smoothPatchOperator μ A f v‖^2) ∂ν) ≤
      C * ∫⁻ u, ENNReal.ofReal (‖f u‖^2) ∂μ := by
  apply (smoothPatch_adjoint_positive μ ν A hA f hf M B hM hB hAb hfb).trans
  have hK := (smoothPatch_adjointKernel_measurable ν A hA).norm.ennreal_ofReal
  have hs := smoothPatch_schur_positive μ
    (fun p => ENNReal.ofReal ‖smoothPatchAdjointKernel ν A p‖) hK
    (fun x => ‖f x‖) hf.norm C hrow hcol
  simpa only [abs_of_nonneg (norm_nonneg _)] using hs

end Falconer
