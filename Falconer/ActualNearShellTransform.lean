import Falconer.ActualNearShellCells
import Mathlib.MeasureTheory.Integral.Prod

/-! Actual normalized endpoint transform on the original class
measure. The phase already includes the radial frequency and may be
any jointly measurable smooth-chart eikonal phase. -/
open Set MeasureTheory
open scoped ComplexConjugate BigOperators
namespace Falconer
noncomputable section

variable {Z E : Type*} [MeasurableSpace Z] [MeasurableSpace E]

def nearShellIntegrand (Φ : Z × E → ℝ) (m : Z × E → ℂ) (p : Z × E) : ℂ :=
  Complex.exp ((Φ p : ℂ)*Complex.I)*m p

theorem nearShellIntegrand_measurable (Φ : Z × E → ℝ) (m : Z × E → ℂ)
    (hΦ : Measurable Φ) (hm : Measurable m) :
    Measurable (nearShellIntegrand Φ m) :=
  ((Complex.continuous_exp.measurable.comp
    ((Complex.continuous_ofReal.measurable.comp hΦ).mul_const Complex.I))).mul hm

theorem nearShellIntegrand_norm (Φ : Z × E → ℝ) (m : Z × E → ℂ) (p : Z × E) :
    ‖nearShellIntegrand Φ m p‖ = ‖m p‖ := by
  simp [nearShellIntegrand,norm_mul,Complex.norm_exp_ofReal_mul_I]

def nearShellTransform (μ : Measure E) (A : Set E) (M : ℝ)
    (Φ : Z × E → ℝ) (m : Z × E → ℂ) (z : Z) : ℂ :=
  (M:ℂ)⁻¹ * ∫ x in A, nearShellIntegrand Φ m (z,x) ∂μ

theorem nearShellTransform_measurable
    (μ : Measure E) [IsFiniteMeasure μ] (A : Set E) (M : ℝ)
    (Φ : Z × E → ℝ) (m : Z × E → ℂ) (hΦ : Measurable Φ) (hm : Measurable m) :
    Measurable (nearShellTransform μ A M Φ m) := by
  unfold nearShellTransform
  exact measurable_const.mul (((nearShellIntegrand_measurable Φ m hΦ hm).stronglyMeasurable.integral_prod_right' (ν:=μ.restrict A)).measurable)

theorem nearShellTransform_bound
    (μ : Measure E) [IsFiniteMeasure μ] (A : Set E) (M B : ℝ) (hB : 0 ≤ B)
    (Φ : Z × E → ℝ) (m : Z × E → ℂ) (hm : ∀ p, ‖m p‖ ≤ B) (z : Z) :
    ‖nearShellTransform μ A M Φ m z‖ ≤ |M|⁻¹*(B*μ.real univ) := by
  unfold nearShellTransform
  rw [norm_mul,norm_inv,Complex.norm_real,Real.norm_eq_abs]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have h := norm_integral_le_of_norm_le_const (μ:=μ.restrict A) (C:=B)
    (Filter.Eventually.of_forall fun x => (nearShellIntegrand_norm Φ m (z,x)).trans_le (hm _))
  refine h.trans ?_
  apply mul_le_mul_of_nonneg_left _ hB
  exact ENNReal.toReal_mono (measure_ne_top μ _)
    (Measure.restrict_le_self (s:=A) (μ:=μ) (Set.univ : Set E))

theorem nearShellIntegrand_integrable
    (μ : Measure E) [IsFiniteMeasure μ] (A : Set E)
    (Φ : Z × E → ℝ) (m : Z × E → ℂ) (hΦ : Measurable Φ) (hm : Measurable m)
    (B : ℝ) (hmB : ∀ p, ‖m p‖ ≤ B) (z : Z) :
    IntegrableOn (fun x => nearShellIntegrand Φ m (z,x)) A μ := by
  unfold IntegrableOn
  apply (integrable_const B).mono'
    ((nearShellIntegrand_measurable Φ m hΦ hm).comp
      (measurable_const.prodMk measurable_id)).aestronglyMeasurable
  exact Filter.Eventually.of_forall fun x => (nearShellIntegrand_norm Φ m (z,x)).trans_le (hmB _)

end

section
variable {Z E : Type} [MeasurableSpace Z] [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {d : ℕ}

/-- Exact model ratio for the same integrand before/after splitting.
The child is not a new normalized probability law: the original
measure and all symbols are unchanged. -/
theorem nearShellTransform_split
    (b : OrthonormalBasis (Fin d) ℝ E) (o : E) {h : ℝ} (hh : 0 < h)
    (X : Set E) (hX : MeasurableSet X) (s : Finset (Fin d → ℤ))
    (hs : ∀ x ∈ X, nearShellAddress b o h x ∈ s)
    (μ : Measure E) [IsFiniteMeasure μ] (M N B : ℝ) (hN : 0 < N)
    (Φ : Z × E → ℝ) (m : Z × E → ℂ) (hΦ : Measurable Φ) (hm : Measurable m)
    (hmB : ∀ p, ‖m p‖ ≤ B) (z : Z) :
    nearShellTransform μ X M Φ m z = (N/M:ℝ) *
      ∑ i ∈ s, nearShellTransform μ (nearShellCell b o h X i) N Φ m z := by
  unfold nearShellTransform
  rw [nearShellCell_integral_split b o hh X hX s hs μ _
    (nearShellIntegrand_integrable μ X Φ m hΦ hm B hmB z),← Finset.mul_sum]
  push_cast
  have hNc : (N:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hN.ne'
  rw [←mul_assoc]
  congr 1
  by_cases hM0 : (M:ℂ) = 0
  · simp [hM0]
  · field_simp [hM0,hNc]

end
end Falconer
