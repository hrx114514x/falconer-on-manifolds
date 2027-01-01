import Falconer.ActualShellWordEnergyInputs
open Set MeasureTheory
open scoped BigOperators ENNReal
namespace Falconer
noncomputable section

variable {X Y V ι : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace V]
  [Fintype ι]

/-- Fubini and finite summation for the actual inverse expansion.
The only inputs to integrability are joint measurability and uniform
boundedness of the compact geometric times endpoint factors. -/
theorem actualShell_integrate_tag_identity
    (μ : Measure X) (ν : Measure Y) (σ : Measure V)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] [IsFiniteMeasure σ]
    (K : ι → V×(X×Y)→ℂ) (c : ι→ℂ) (main : X×Y→ℂ)
    (hK : ∀ i, Measurable (K i))
    (hb : ∀ i, ∃ B:ℝ, ∀ z, ‖K i z‖≤B)
    (heq : ∀ᵐ z ∂μ.prod ν, main z = ∫ θ, ∑ i, c i * K i (θ,z) ∂σ) :
    Integrable main (μ.prod ν) ∧
      (∫ z, main z ∂μ.prod ν) = ∑ i, c i * ∫ θ, ∫ z, K i (θ,z) ∂μ.prod ν ∂σ := by
  classical
  have hI (i : ι) : Integrable (K i) (σ.prod (μ.prod ν)) := by
    obtain ⟨B,hB⟩ := hb i
    exact (integrable_const B).mono' (hK i).aestronglyMeasurable (Filter.Eventually.of_forall hB)
  have hsum : Integrable (fun z => ∑ i, c i*K i z) (σ.prod (μ.prod ν)) :=
    integrable_finset_sum _ fun i _ => (hI i).const_mul _
  have hswap : Integrable (fun z : (X×Y)×V => ∑ i, c i*K i (z.2,z.1)) ((μ.prod ν).prod σ) :=
    (Measure.measurePreserving_swap.integrable_comp hsum.aestronglyMeasurable).mpr hsum
  have hmain : Integrable main (μ.prod ν) :=
    hsum.integral_prod_right.congr (Filter.EventuallyEq.symm heq)
  refine ⟨hmain,?_⟩
  rw [integral_congr_ae heq, integral_integral_swap hswap]
  calc
    _ = ∫ p, ∑ i, c i*K i p ∂σ.prod (μ.prod ν) := (integral_prod _ hsum).symm
    _ = _ := ?_

  rw [integral_finset_sum _ (fun i _ => (hI i).const_mul _)]
  apply Finset.sum_congr rfl
  intro i hi
  rw [integral_const_mul,integral_prod _ (hI i)]

end
end Falconer
