import Mathlib.Analysis.Distribution.FourierSchwartz
import Falconer.FourierSeparation

open Set
open scoped ContDiff SchwartzMap
namespace Falconer

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Compact smooth spatial coefficients give actual Schwartz amplitudes. -/
noncomputable def compactSchwartzAmplitude (f : V → ℂ)
    (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) : 𝓢(V, ℂ) where
  toFun := f
  smooth' := hf
  decay' k n := by
    let g : V → ℝ := fun x => ‖x‖ ^ k * ‖iteratedFDeriv ℝ n f x‖
    have hg : Continuous g := (continuous_norm.pow k).mul
      (hf.continuous_iteratedFDeriv (m := n) (WithTop.coe_le_coe.mpr le_top)).norm
    have hb := hc.bddAbove_image hg.continuousOn
    obtain ⟨C, hC⟩ := hb
    refine ⟨max C 0, fun x => ?_⟩
    by_cases hx : x ∈ tsupport f
    · exact (hC (mem_image_of_mem g hx)).trans (le_max_left _ _)
    · have hz : iteratedFDeriv ℝ n f x = 0 := by
        exact not_not.mp (fun hne =>
          hx (tsupport_iteratedFDeriv_subset n (subset_closure hne)))
      simp [hz]

@[simp] theorem compactSchwartzAmplitude_apply (f : V → ℂ)
    (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) (x : V) :
    compactSchwartzAmplitude f hf hc x = f x := rfl


section Fourier
open MeasureTheory
open scoped FourierTransform BigOperators

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem norm_separatedCoefficient_compact_le (f : E → ℂ)
    (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) (ξ : E) :
    let l := Module.finrank ℝ E + 1
    ‖separatedCoefficient f ξ‖ ≤
      2 ^ l * ((∫ x : E, ‖f x‖) +
        2 ^ l * ∑ j ∈ Finset.range (l + 1), ∫ x : E, ‖iteratedFDeriv ℝ j f x‖) :=
  norm_separatedCoefficient_le (compactSchwartzAmplitude f hf hc) ξ

theorem compact_separated_weighted_inversion (f : E → ℂ)
    (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) (x y : E) :
    f (x + y) = ∫ ξ, separatedCoefficient f ξ *
      (endpointChar ξ x * endpointChar ξ y) ∂(separationMeasure : Measure E) := by
  let A := compactSchwartzAmplitude f hf hc
  simpa only [mul_assoc] using schwartz_separated_weighted_inversion A x y

/-- A shared list of spatial L¹ jet budgets controls every parameter and
every frequency with the same constant. -/
theorem uniform_norm_separatedCoefficient_compact_le {P : Type*} (f : P → E → ℂ)
    (hf : ∀ p, ContDiff ℝ ∞ (f p)) (hc : ∀ p, HasCompactSupport (f p))
    (B₀ : ℝ) (B : ℕ → ℝ) (h₀ : ∀ p, (∫ x : E, ‖f p x‖) ≤ B₀)
    (hB : ∀ p j, (∫ x : E, ‖iteratedFDeriv ℝ j (f p) x‖) ≤ B j)
    (p : P) (ξ : E) :
    let l := Module.finrank ℝ E + 1
    ‖separatedCoefficient (f p) ξ‖ ≤
      2 ^ l * (B₀ + 2 ^ l * ∑ j ∈ Finset.range (l + 1), B j) := by
  dsimp only
  apply (norm_separatedCoefficient_compact_le (f p) (hf p) (hc p) ξ).trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact add_le_add (h₀ p)
    (mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun j _ => hB p j)) (by positivity))

end Fourier
end Falconer
