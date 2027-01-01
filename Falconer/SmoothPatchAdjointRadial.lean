import Falconer.SmoothPatchAdjoint
import Falconer.SmoothPatchSchurRadial

/-! Actual R^-dimension squared operator estimate from the polynomial
adjoint kernel bound on the compact input support. Zero extension
ensures the global kernel bound used by Schur outside that support. -/
open Set Metric MeasureTheory
open scoped ENNReal
namespace Falconer
variable {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace Y]

theorem smoothPatch_adjoint_radial_restrict
    (μ : Measure E) [μ.IsAddHaarMeasure] (ν : Measure Y) [IsFiniteMeasure ν]
    (S : Set E) (hS : μ S < ⊤)
    (A : Y × E → ℂ) (hA : Measurable A) (f : E → ℂ) (hf : Measurable f)
    (M B : ℝ) (hM : 0 ≤ M) (hB : 0 ≤ B)
    (hAb : ∀ q, ‖A q‖ ≤ M) (hfb : ∀ u, ‖f u‖ ≤ B)
    (hAzero : ∀ v u, u ∉ S → A (v,u) = 0)
    (R m C : ℝ) (hR : 0 < R) (hm : (Module.finrank ℝ E:ℝ) < m) (hC : 0 ≤ C)
    (hK : ∀ x ∈ S, ∀ y ∈ S, ‖smoothPatchAdjointKernel ν A (x,y)‖ ≤ C*(1+R*dist x y)^(-m)) :
    (∫⁻ v, ENNReal.ofReal (‖smoothPatchOperator (μ.restrict S) A f v‖^2) ∂ν) ≤
      ENNReal.ofReal (C*(μ (ball 0 1)).toReal*(2:ℝ)^(Module.finrank ℝ E:ℝ) /
        (1-(2:ℝ)^((Module.finrank ℝ E:ℝ)-m))*R^(-(Module.finrank ℝ E:ℝ))) *
      ∫⁻ u, ENNReal.ofReal (‖f u‖^2) ∂μ.restrict S := by
  letI : IsFiniteMeasure (μ.restrict S) := ⟨by rwa [Measure.restrict_apply MeasurableSet.univ, univ_inter]⟩
  let K := fun p => ENNReal.ofReal ‖smoothPatchAdjointKernel ν A p‖
  have hKg (x y : E) : K (x,y) ≤ ENNReal.ofReal (C*(1+R*dist x y)^(-m)) := by
    by_cases hx : x ∈ S
    · by_cases hy : y ∈ S
      · exact ENNReal.ofReal_le_ofReal (hK x hx y hy)
      · simp [K,smoothPatchAdjointKernel,hAzero _ _ hy]
    · simp [K,smoothPatchAdjointKernel,hAzero _ _ hx]
  apply smoothPatch_adjoint_schur (μ.restrict S) ν A hA f hf M B hM hB hAb hfb
  · intro x
    exact (lintegral_mono' Measure.restrict_le_self le_rfl).trans
      (smoothPatch_haar_kernel_row μ R m C hR hm hC K hKg x)
  · intro y
    exact (lintegral_mono' Measure.restrict_le_self le_rfl).trans
      (smoothPatch_haar_kernel_row μ R m C hR hm hC (fun p => K (p.2,p.1))
        (fun x y => by rw [dist_comm]; exact hKg y x) y)

end Falconer
