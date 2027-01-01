import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

open MeasureTheory
open scoped ComplexConjugate

namespace Falconer

/-- The oscillatory factor does not enlarge the bound for a measurable symbol. -/
theorem measurable_bounded_phase_symbol {X : Type*} [MeasurableSpace X]
    (θ : X → ℝ) (b : X → ℂ) {C : ℝ}
    (hθ : Measurable θ) (hb : Measurable b) (hC : ∀ x, ‖b x‖ ≤ C) :
    Measurable (fun x => Complex.exp ((θ x : ℂ) * Complex.I) * b x) ∧
      ∀ x, ‖Complex.exp ((θ x : ℂ) * Complex.I) * b x‖ ≤ C := by
  refine ⟨?_, fun x => ?_⟩
  · exact (Complex.continuous_exp.measurable.comp
      ((Complex.continuous_ofReal.measurable.comp hθ).mul measurable_const)).mul hb
  · simpa only [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul] using hC x

/-- Bounded measurable row and column kernels and the bounded weight make
the whole pairing jointly integrable on the finite outer/spatial product.
The row and column factors can each be products of two raw phase symbols. -/
theorem integrable_weighted_paired_kernel
    {T U V : Type*} [MeasurableSpace T] [MeasurableSpace U] [MeasurableSpace V]
    (ρ : Measure T) (μ : Measure U) (ν : Measure V)
    [IsFiniteMeasure ρ] [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (w : T → ℂ) (f : T × U → ℂ) (g : T × V → ℂ) {W F G : ℝ}
    (hw : Measurable w) (hf : Measurable f) (hg : Measurable g)
    (hW : ∀ t, ‖w t‖ ≤ W) (hF : ∀ z, ‖f z‖ ≤ F) (hG : ∀ z, ‖g z‖ ≤ G) :
    Integrable (fun p : T × (U × V) =>
      w p.1 * (f (p.1, p.2.1) * conj (g (p.1, p.2.2)))) (ρ.prod (μ.prod ν)) := by
  apply (integrable_const (W * (F * G))).mono'
  · apply Measurable.aestronglyMeasurable
    exact (hw.comp measurable_fst).mul
      ((hf.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))).mul
        (RCLike.continuous_conj.measurable.comp
          (hg.comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd)))))
  · exact ae_of_all _ fun p => by
      rw [norm_mul, norm_mul, Complex.norm_conj]
      apply mul_le_mul (hW p.1) (mul_le_mul (hF _) (hG _) (norm_nonneg _)
        ((norm_nonneg (f (p.1, p.2.1))).trans (hF (p.1, p.2.1))))
      · positivity
      · exact (norm_nonneg (w p.1)).trans (hW p.1)

/-- Joint integrability in the exact coordinates used by the four-point
edge transfer, from four individual bounded measurable kernels. -/
theorem integrable_weighted_four_spatial
    {T A B C D : Type*} [MeasurableSpace T]
    [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C] [MeasurableSpace D]
    (ρ : Measure T) (μ₁ : Measure A) (μ₂ : Measure B) (ν₁ : Measure C) (ν₂ : Measure D)
    [IsFiniteMeasure ρ] [IsFiniteMeasure μ₁] [IsFiniteMeasure μ₂]
    [IsFiniteMeasure ν₁] [IsFiniteMeasure ν₂]
    (w : T → ℂ) (f₁ : T × A → ℂ) (f₂ : T × B → ℂ)
    (g₁ : T × C → ℂ) (g₂ : T × D → ℂ) {W F₁ F₂ G₁ G₂ : ℝ}
    (hw : Measurable w) (hf₁ : Measurable f₁) (hf₂ : Measurable f₂)
    (hg₁ : Measurable g₁) (hg₂ : Measurable g₂)
    (hW : ∀ t, ‖w t‖ ≤ W)
    (hF₁ : ∀ z, ‖f₁ z‖ ≤ F₁) (hF₂ : ∀ z, ‖f₂ z‖ ≤ F₂)
    (hG₁ : ∀ z, ‖g₁ z‖ ≤ G₁) (hG₂ : ∀ z, ‖g₂ z‖ ≤ G₂) :
    Integrable (fun q : T × ((A × B) × (C × D)) =>
      w q.1 * ((f₁ (q.1, q.2.1.1) * f₂ (q.1, q.2.1.2)) *
        conj (g₁ (q.1, q.2.2.1) * g₂ (q.1, q.2.2.2))))
      (ρ.prod ((μ₁.prod μ₂).prod (ν₁.prod ν₂))) := by
  refine integrable_weighted_paired_kernel ρ (μ₁.prod μ₂) (ν₁.prod ν₂) w
    (fun z => f₁ (z.1, z.2.1) * f₂ (z.1, z.2.2))
    (fun z => g₁ (z.1, z.2.1) * g₂ (z.1, z.2.2))
    hw ?_ ?_ hW ?_ ?_ (F := F₁ * F₂) (G := G₁ * G₂)
  · exact (hf₁.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))).mul
      (hf₂.comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd)))
  · exact (hg₁.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))).mul
      (hg₂.comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd)))
  · intro z
    rw [norm_mul]
    exact mul_le_mul (hF₁ _) (hF₂ _) (norm_nonneg _) ((norm_nonneg _).trans (hF₁ (z.1, z.2.1)))
  · intro z
    rw [norm_mul]
    exact mul_le_mul (hG₁ _) (hG₂ _) (norm_nonneg _) ((norm_nonneg _).trans (hG₁ (z.1, z.2.1)))

end Falconer
