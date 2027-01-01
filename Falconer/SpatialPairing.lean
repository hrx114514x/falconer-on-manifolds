import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Analysis.Complex.Basic

namespace Falconer
open MeasureTheory Set
open scoped ComplexConjugate

/-- Group the four spatial variables by row and column. Conjugation
commutes with integration, with no need to permute the product. -/
theorem integral_four_spatial_pairing
    {A B C D : Type*}
    [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C] [MeasurableSpace D]
    (μ₁ : Measure A) (μ₂ : Measure B) (ν₁ : Measure C) (ν₂ : Measure D)
    [SFinite μ₁] [SFinite μ₂] [SFinite ν₁] [SFinite ν₂]
    (f₁ : A → ℂ) (f₂ : B → ℂ) (g₁ : C → ℂ) (g₂ : D → ℂ) :
    (∫ z, (f₁ z.1.1 * f₂ z.1.2) * conj (g₁ z.2.1 * g₂ z.2.2)
      ∂(μ₁.prod μ₂).prod (ν₁.prod ν₂)) =
    ((∫ x, f₁ x ∂μ₁) * (∫ x, f₂ x ∂μ₂)) *
      conj ((∫ x, g₁ x ∂ν₁) * (∫ x, g₂ x ∂ν₂)) := by
  rw [integral_prod_mul (μ := μ₁.prod μ₂) (ν := ν₁.prod ν₂) (fun z => f₁ z.1 * f₂ z.2)
      (fun z => conj (g₁ z.1 * g₂ z.2)), integral_conj,
      integral_prod_mul f₁ f₂, integral_prod_mul g₁ g₂]

/-- The integration factor of a uniform four-point estimate consists
exactly of four raw masses. There is no division, including for null cells. -/
theorem measureReal_prod_four_univ
    {A B C D : Type*}
    [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C] [MeasurableSpace D]
    (μ₁ : Measure A) (μ₂ : Measure B) (ν₁ : Measure C) (ν₂ : Measure D)
    [SFinite μ₁] [SFinite μ₂] [SFinite ν₁] [SFinite ν₂] :
    ((μ₁.prod μ₂).prod (ν₁.prod ν₂)).real univ =
      (μ₁.real univ * μ₂.real univ) * (ν₁.real univ * ν₂.real univ) := by
  rw [Measure.real, ← univ_prod_univ, Measure.prod_prod,
    ← univ_prod_univ (α := A) (β := B), ← univ_prod_univ (α := C) (β := D),
    Measure.prod_prod, Measure.prod_prod]
  simp only [Measure.real, ENNReal.toReal_mul]

/-- Specialization to the four raw restricted cell measures. -/
theorem measureReal_prod_four_restrict_univ
    {A B C D : Type*}
    [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C] [MeasurableSpace D]
    (μ₁ : Measure A) (μ₂ : Measure B) (ν₁ : Measure C) (ν₂ : Measure D)
    [SFinite μ₁] [SFinite μ₂] [SFinite ν₁] [SFinite ν₂]
    (a : Set A) (b : Set B) (c : Set C) (d : Set D) :
    (((μ₁.restrict a).prod (μ₂.restrict b)).prod
      ((ν₁.restrict c).prod (ν₂.restrict d))).real univ =
      (μ₁.real a * μ₂.real b) * (ν₁.real c * ν₂.real d) := by
  rw [measureReal_prod_four_univ]
  simp only [measureReal_restrict_apply_univ]

end Falconer
