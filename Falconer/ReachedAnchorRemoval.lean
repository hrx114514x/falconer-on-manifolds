import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.Complex.Basic

/-! Reached anchor masks are spatially constant on each child. They can
be factored from the child transform, then discarded in the positive
squared energy. The factors already differentiated need not be bounded
by one; their true normalized constants are retained. -/
open MeasureTheory Set
open scoped BigOperators ENNReal
namespace Falconer
noncomputable section

variable {X W L : Type*} [MeasurableSpace X]

/-- A finite collection of anchor choices is constant on a child if each
anchor lookup is constant there. No regularity of the spatial partition
is needed for this algebraic equality. -/
theorem reachedAnchor_product_eq
    (s : Finset L) (anchor : L → X → X) (z : L → X)
    (m : L → X → W → ℂ) (Q : Set X)
    (h : ∀ i ∈ s, ∀ x ∈ Q, anchor i x = z i)
    {x : X} (hx : x ∈ Q) (ω : W) :
    (∏ i ∈ s, m i (anchor i x) ω) = ∏ i ∈ s, m i (z i) ω := by
  apply Finset.prod_congr rfl
  intro i hi
  rw [h i hi x hx]

/-- Factor a reached anchor out of a restricted complex integral. -/
theorem reachedAnchor_integral_eq
    (μ : Measure X) (Q : Set X) (hQ : MeasurableSet Q)
    (f m : X → ℂ) (c : ℂ) (hm : ∀ x ∈ Q, m x = c) :
    (∫ x in Q, m x * f x ∂μ) = c * ∫ x in Q, f x ∂μ := by
  rw [← integral_const_mul]
  apply setIntegral_congr_fun hQ
  intro x hx
  change m x * f x = c * f x
  rw [hm x hx]

/-- Genuine squared energy inequality; the constant factor is discarded
only after taking the squared norm. -/
theorem reachedAnchor_squared_le
    (μ : Measure X) (Q : Set X) (hQ : MeasurableSet Q)
    (f m : X → ℂ) (c : ℂ) (hm : ∀ x ∈ Q, m x = c)
    {C : ℝ} (hC : 0 ≤ C) (hc : ‖c‖ ≤ C) :
    ‖∫ x in Q, m x * f x ∂μ‖ ^ 2 ≤
      C^2 * ‖∫ x in Q, f x ∂μ‖ ^ 2 := by
  rw [reachedAnchor_integral_eq μ Q hQ f m c hm, norm_mul, mul_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hc 2) (sq_nonneg _)

theorem reachedAnchor_product_norm_bound
    (s : Finset L) (c : L → ℂ) (C : L → ℝ)
    (hC : ∀ i ∈ s, 0 ≤ C i) (hc : ∀ i ∈ s, ‖c i‖ ≤ C i) :
    ‖∏ i ∈ s, c i‖ ≤ ∏ i ∈ s, C i := by
  rw [norm_prod]
  exact Finset.prod_le_prod (fun i _ => norm_nonneg _) hc

theorem reachedAnchor_product_sq_le
    (μ : Measure X) (Q : Set X) (hQ : MeasurableSet Q)
    (s : Finset L) (anchor : L → X → X) (z : L → X)
    (m : L → X → W → ℂ) (f : X → ℂ) (ω : W)
    (h : ∀ i ∈ s, ∀ x ∈ Q, anchor i x = z i)
    (C : L → ℝ) (hC : ∀ i ∈ s, 0 ≤ C i)
    (hc : ∀ i ∈ s, ‖m i (z i) ω‖ ≤ C i) :
    ‖∫ x in Q, (∏ i ∈ s, m i (anchor i x) ω) * f x ∂μ‖^2 ≤
      (∏ i ∈ s, C i)^2 * ‖∫ x in Q, f x ∂μ‖^2 := by
  apply reachedAnchor_squared_le μ Q hQ f _ (∏ i ∈ s, m i (z i) ω)
  · exact fun x hx => reachedAnchor_product_eq s anchor z m Q h hx ω
  · exact Finset.prod_nonneg hC
  · exact reachedAnchor_product_norm_bound s _ C hC hc

/-- A nonnegative energy is monotone under pointwise bounds, even for
a singular angular measure. -/
theorem reachedAnchor_lintegral_le {Ω : Type*} [MeasurableSpace Ω]
    (ν : Measure Ω) (F G : Ω → ℂ) (C : ℝ≥0∞)
    (h : ∀ ω, ENNReal.ofReal (‖F ω‖^2) ≤ C * ENNReal.ofReal (‖G ω‖^2))
    (hG : Measurable fun ω => ENNReal.ofReal (‖G ω‖^2)) :
    ∫⁻ ω, ENNReal.ofReal (‖F ω‖^2) ∂ν ≤
      C * ∫⁻ ω, ENNReal.ofReal (‖G ω‖^2) ∂ν := by
  exact (lintegral_mono h).trans_eq (lintegral_const_mul C hG)

end
end Falconer
