import Falconer.RenKakeyaIntegral
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-! Actual Haar dilation in the Euclidean Kakeya expression. The unit
radius Carbery–Valdimarsson hypothesis is the only deep premise; its
physical-radius version follows by exact change of variables. -/
namespace Falconer
noncomputable section
open Set MeasureTheory Metric
open scoped ENNReal RealInnerProductSpace BigOperators
open Classical

variable {d m : ℕ} {ι : Type} [Fintype ι]

theorem renPerpendicular_smul_real {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    (w z : E) (r : ℝ) :
    renPerpendicular w (r•z) = r•renPerpendicular w z := by
  rw [renPerpendicular,renPerpendicular,real_inner_smul_left,smul_sub,smul_smul]

theorem renAnchorTube_scale {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    (w a x : E) {r : ℝ} (hr : 0 < r) :
    x ∈ renAnchorTube w a r ↔ r⁻¹•x ∈ renAnchorTube w (r⁻¹•a) 1 := by
  change ‖renPerpendicular w (x-a)‖ ≤ r ↔
    ‖renPerpendicular w (r⁻¹•x-r⁻¹•a)‖ ≤ 1
  rw [← smul_sub,renPerpendicular_smul_real,norm_smul,Real.norm_eq_abs,
    abs_of_nonneg (inv_nonneg.mpr hr.le),inv_mul_eq_div]
  simpa using (div_le_iff₀ hr : ‖renPerpendicular w (x-a)‖/r ≤ 1 ↔
    ‖renPerpendicular w (x-a)‖ ≤ 1*r).symm

theorem renKakeyaTupleTube_scale (a w : ι → RenKakeyaSpace d) (f : Fin m → ι)
    (x : RenKakeyaSpace d) {r : ℝ} (hr : 0 < r) :
    x ∈ renKakeyaTupleTube a w r f ↔
      r⁻¹•x ∈ renKakeyaTupleTube (fun t => r⁻¹•a t) w 1 f := by
  simp only [renKakeyaTupleTube,mem_iInter]
  exact forall_congr' (fun i => renAnchorTube_scale _ _ _ hr)

theorem renKakeyaExpression_scale (T : Fin m → Finset ι)
    (a w : ι → RenKakeyaSpace d) (x : RenKakeyaSpace d)
    {r : ℝ} (hr : 0 < r) :
    renKakeyaExpression T a w r x =
      renKakeyaExpression T (fun t => r⁻¹•a t) w 1 (r⁻¹•x) := by
  unfold renKakeyaExpression renKakeyaSum
  congr 1
  apply Finset.sum_congr rfl
  intro f hf
  by_cases hx : x ∈ renKakeyaTupleTube a w r f
  · rw [Set.indicator_of_mem hx,Set.indicator_of_mem ((renKakeyaTupleTube_scale a w f x hr).mp hx)]
  · rw [Set.indicator_of_not_mem hx,Set.indicator_of_not_mem (fun h =>
      hx ((renKakeyaTupleTube_scale a w f x hr).mpr h))]

theorem renKakeya_volume_scale_inv {r : ℝ} (hr : 0 < r) :
    Measure.map (fun x : RenKakeyaSpace d => r⁻¹•x) volume =
      (ENNReal.ofReal r)^d • (volume : Measure (RenKakeyaSpace d)) := by
  rw [Measure.map_addHaar_smul _ (inv_ne_zero hr.ne')]
  have hdim : Module.finrank ℝ (RenKakeyaSpace d) = d := by simp [RenKakeyaSpace]
  rw [hdim,inv_pow,inv_inv,abs_of_nonneg (pow_nonneg hr.le _),ENNReal.ofReal_pow hr.le]

/-- The exact Jacobian factor r^d, no loss exponent. -/
theorem renKakeyaIntegral_scale (T : Fin m → Finset ι)
    (a w : ι → RenKakeyaSpace d) {r : ℝ} (hr : 0 < r) :
    (∫⁻ x, renKakeyaExpression T a w r x) =
      ENNReal.ofReal r^d*(∫⁻ x, renKakeyaExpression T (fun t => r⁻¹•a t) w 1 x) := by
  have hf : Measurable (renKakeyaExpression T (fun t => r⁻¹•a t) w 1) :=
    renKakeyaExpression_measurable _ _ _ _
  calc
    _ = ∫⁻ x, renKakeyaExpression T (fun t => r⁻¹•a t) w 1 (r⁻¹•x) := by
      apply lintegral_congr
      exact fun x => renKakeyaExpression_scale T a w x hr
    _ = ∫⁻ x, renKakeyaExpression T (fun t => r⁻¹•a t) w 1 x
        ∂(Measure.map (fun x : RenKakeyaSpace d => r⁻¹•x) volume) :=
      (lintegral_map hf (measurable_const_smul r⁻¹)).symm
    _ = _ := by rw [renKakeya_volume_scale_inv hr,lintegral_smul_measure,smul_eq_mul]

/-- Ren 2.28 is used only in this explicit unit-cylinder form.
All rescaling afterwards is formalized. -/
def renCarberyValdimarssonUnitBound (d m : ℕ) (K : ℝ≥0∞) : Prop :=
  ∀ (ι : Type) [Fintype ι], ∀ (T : Fin m → Finset ι)
    (a w : ι → RenKakeyaSpace d), (∀ t, ‖w t‖ = 1) →
      (∫⁻ x, renKakeyaExpression T a w 1 x) ≤
        K*∏ i, ((T i).card:ℝ≥0∞)^(renKakeyaExponent m)

theorem renCarberyValdimarsson_rescale (d m : ℕ) (K : ℝ≥0∞)
    (hCV : renCarberyValdimarssonUnitBound d m K) :
    renCarberyValdimarssonBound d m K := by
  intro ι hι T a w hw r hr
  rw [renKakeyaIntegral_scale T a w hr]
  exact (mul_le_mul_left' (hCV ι T _ w hw) _).trans_eq (by ring)

end
end Falconer
