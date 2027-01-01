import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.Complex.Basic

open MeasureTheory Filter

namespace Falconer

variable {A X : Type*} [MeasurableSpace A] [MeasurableSpace X]
variable {μ : Measure A} {ν : Measure X}
variable (w : A → ℝ) (b : A → X → ℂ)

noncomputable def incidenceMass : ℝ :=
  ∫ z : A × X, w z.1 * ‖b z.1 z.2‖ ^ 2 ∂μ.prod ν

/-- A positive weighted mass supplies a witness in any prescribed
product-almost-everywhere region. No continuity in the cell variable is used. -/
theorem has_witness_in_of_incidenceMass_pos
    (S : Set (A × X)) (hS : ∀ᵐ z ∂μ.prod ν, z ∈ S)
    (hp : 0 < incidenceMass (μ := μ) (ν := ν) w b) :
    ∃ z ∈ S, 0 < w z.1 ∧ b z.1 z.2 ≠ 0 := by
  by_contra! h
  have hz : (fun z : A × X => w z.1 * ‖b z.1 z.2‖ ^ 2) ≤ᵐ[μ.prod ν] 0 := by
    filter_upwards [hS] with z hzs
    rcases le_or_gt (w z.1) 0 with hw | hw
    · exact mul_nonpos_of_nonpos_of_nonneg hw (sq_nonneg _)
    · simp [h z hzs hw]
  exact (not_lt_of_ge (integral_nonpos_of_ae hz)) hp

theorem has_witness_of_incidenceMass_pos
    (hp : 0 < incidenceMass (μ := μ) (ν := ν) w b) :
    ∃ a x, 0 < w a ∧ b a x ≠ 0 := by
  obtain ⟨⟨a,x⟩, _, h⟩ :=
    has_witness_in_of_incidenceMass_pos w b Set.univ (by simp) hp
  exact ⟨a,x,h⟩

theorem ae_ae_symbol_zero_of_incidenceMass_zero [SFinite ν]
    (hw : ∀ a, 0 ≤ w a)
    (hi : Integrable (fun z : A × X => w z.1 * ‖b z.1 z.2‖ ^ 2) (μ.prod ν))
    (hz : incidenceMass (μ := μ) (ν := ν) w b = 0) :
    ∀ᵐ a ∂μ, 0 < w a → ∀ᵐ x ∂ν, b a x = 0 := by
  have hp : (0 : A × X → ℝ) ≤ fun z => w z.1 * ‖b z.1 z.2‖ ^ 2 :=
    fun z => mul_nonneg (hw _) (sq_nonneg _)
  have e := (integral_eq_zero_iff_of_nonneg hp hi).mp hz
  have e' := Measure.ae_ae_of_ae_prod e
  filter_upwards [e'] with a ha hwa
  filter_upwards [ha] with x hx
  have hz' : w a * ‖b a x‖ ^ 2 = 0 := hx
  exact norm_eq_zero.mp (pow_eq_zero ((mul_eq_zero.mp hz').resolve_left (ne_of_gt hwa)))

theorem ae_weight_mul_transform_zero_of_incidenceMass_zero [SFinite ν]
    (hw : ∀ a, 0 ≤ w a)
    (hi : Integrable (fun z : A × X => w z.1 * ‖b z.1 z.2‖ ^ 2) (μ.prod ν))
    (hz : incidenceMass (μ := μ) (ν := ν) w b = 0)
    (K : A → X → ℂ) :
    ∀ᵐ a ∂μ, (w a : ℂ) * (∫ x, K a x * b a x ∂ν) = 0 := by
  filter_upwards [ae_ae_symbol_zero_of_incidenceMass_zero w b hw hi hz] with a ha
  rcases eq_or_lt_of_le (hw a) with h | h
  · simp [← h]
  · have hzero : (fun x => K a x * b a x) =ᵐ[ν] (fun _ => 0) := by
      filter_upwards [ha h] with x hx
      simp [hx]
    rw [integral_congr_ae hzero]
    simp

end Falconer
