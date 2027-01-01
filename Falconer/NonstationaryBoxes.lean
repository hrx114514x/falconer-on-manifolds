import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.Complex.Basic

open MeasureTheory Set
open scoped MeasureTheory

namespace Falconer

/-- A transverse integral preserves an integrable bound for the norms of the
one-coordinate oscillatory integrals. -/
theorem norm_setIntegral_prod_le_of_section_bound {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] {μ : Measure α} {ν : Measure β} [SFinite μ] [SFinite ν]
    {s : Set α} {t : Set β} {f : α × β → ℂ} {b : α → ℝ}
    (hf : IntegrableOn f (s ×ˢ t) (μ.prod ν)) (hb : IntegrableOn b s μ)
    (h : ∀ᵐ x ∂(μ.restrict s), ‖∫ y in t, f (x, y) ∂ν‖ ≤ b x) :
    ‖∫ z in s ×ˢ t, f z ∂(μ.prod ν)‖ ≤ ∫ x in s, b x ∂μ := by
  rw [setIntegral_prod f hf]
  refine (norm_integral_le_integral_norm _).trans ?_
  exact integral_mono_of_nonneg (Filter.Eventually.of_forall (fun _ => norm_nonneg _)) hb h

/-- The bound for a constant section estimate pays only the transverse volume. -/
theorem norm_setIntegral_prod_le_of_uniform_section_bound {α β : Type*}
    [MeasurableSpace α] [MeasurableSpace β] {μ : Measure α} {ν : Measure β}
    [SFinite μ] [SFinite ν] {s : Set α} {t : Set β} {f : α × β → ℂ} {B : ℝ}
    (hs : μ s < ⊤) (hf : IntegrableOn f (s ×ˢ t) (μ.prod ν))
    (h : ∀ᵐ x ∂(μ.restrict s), ‖∫ y in t, f (x, y) ∂ν‖ ≤ B) :
    ‖∫ z in s ×ˢ t, f z ∂(μ.prod ν)‖ ≤ μ.real s * B := by
  have hb : IntegrableOn (fun _ : α => B) s μ := integrableOn_const.mpr (Or.inr hs)
  simpa only [setIntegral_const, smul_eq_mul] using
    (norm_setIntegral_prod_le_of_section_bound hf hb h)

/-- A sectionwise normalized integration-by-parts estimate gives decay on the
box. For `N` integrations take `k` to be the `N`-th power of the frequency. -/
theorem norm_setIntegral_prod_le_of_scaled_section_bound {α β : Type*}
    [MeasurableSpace α] [MeasurableSpace β] {μ : Measure α} {ν : Measure β}
    [SFinite μ] [SFinite ν] {s : Set α} {t : Set β} {f : α × β → ℂ}
    {B : ℝ} {k : ℂ} (hk : k ≠ 0)
    (hs : μ s < ⊤) (hf : IntegrableOn f (s ×ˢ t) (μ.prod ν))
    (h : ∀ᵐ x ∂(μ.restrict s), ‖k * (∫ y in t, f (x, y) ∂ν)‖ ≤ B) :
    ‖∫ z in s ×ˢ t, f z ∂(μ.prod ν)‖ ≤ μ.real s * (B / ‖k‖) := by
  apply norm_setIntegral_prod_le_of_uniform_section_bound hs hf
  filter_upwards [h] with x hx
  rw [norm_mul, mul_comm ‖k‖] at hx
  exact (le_div_iff₀ (norm_pos_iff.mpr hk)).mpr hx

end Falconer
