import Falconer.RenOSWScalarUnconditional
import Falconer.RenScalarHeWeightedMixed

namespace Falconer
noncomputable section
open Classical Set Finset Filter
open scoped Pointwise BigOperators Topology

/-- Original weighted interval generation at scale δ/M; the actual
scalar support and mass profile are retained without a deep premise. -/
theorem renSliceScalar_weighted_generated_unconditional
    {α τ C₀ M : ℝ} (hα : 0<α) (hτ : 0<τ) (hC₀ : 0<C₀) (hM : 1≤M) :
    ∃ e : ℝ,0<e ∧ ∃ j : ℕ, ∃ δ₀>0,∀ δ : ℝ,0<δ → δ≤δ₀ →
      ∀ (A : Finset ℝ) (w : ℝ→ℝ),
        (∀ a∈A,0≤w a) → (∑ a∈A,w a)=1 →
        (∀ a∈A,|a|≤δ^(-e)) →
        (∀ c r,δ≤r → r≤1 → renSliceScalarMass A w c r≤C₀*δ^(-e)*r^(2*α)) →
        ∀ v : ℝ, |v|≤δ^τ →
          ∃ a∈renScalarGenerated (insert 1 (A:Set ℝ)) j, |v-a| * M≤δ :=
  renSliceScalar_weighted_generated_from_He hα hτ hC₀ hM (renRealHeFatInterval_unconditional hα)

/-- Original weighted mixed projection growth, with fixed physical
support bound and actual perturbation, no He premise. -/
theorem renSliceScalar_weighted_mixed_unconditional
    {α τ C₀ M : ℝ} (hα : 0<α) (hτ : 0<τ) (hC₀ : 0<C₀) (hM : 1≤M) :
    ∃ e : ℝ,0<e ∧ ∃ j : ℕ, ∀ᶠ R : ℝ in atTop,
      ∀ (A : Finset ℝ) (w : ℝ→ℝ),
        (∀ a∈A,0≤w a) → (∑ a∈A,w a)=1 →
        (∀ a∈A,|a|≤R^e) →
        (∀ c r,R⁻¹≤r → r≤1 → renSliceScalarMass A w c r≤C₀*R^e*r^(2*α)) →
        ∀ (d : ℕ) (X Y : Set (RenScalarSpace d)) (K b : ℝ),
          1≤K → X.Nonempty → (∀ x∈X,∀ i,|x i|≤M) →
          renSliceBounded Y → renScalarGood R⁻¹ X K 1 →
          (∀ a∈A,renScalarGood R⁻¹ X K a) →
          ∀ v : ℝ, |v-1|≤R^(-τ) →
            (renBSGBallNum R⁻¹ (X+(v*b) • Y):ℝ) ≤
            renSliceRuzsaCost d^2*renSliceDilationCost d 2^2*
              (renGeneratedIntervalBudget d j K)^2*renBSGBallNum R⁻¹ (X+b • Y) :=
  renSliceScalar_weighted_mixed_from_He hα hτ hC₀ hM (renRealHeFatInterval_unconditional hα)

end
end Falconer
