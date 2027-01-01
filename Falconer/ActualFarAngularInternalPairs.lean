import Falconer.ActualFarSpatialPairSwap
open Set MeasureTheory Metric Filter
open scoped ContDiff ComplexConjugate ENNReal InnerProductSpace
namespace Falconer
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Outer held-variable Fubini and angular integration before norms.
The whole original four-transform edge pays the original four raw
spatial masses and the radial window mass. The first actual cap
integral estimate may be applied with the held spatial tuple. -/
theorem actualGraphFourTransforms_radial_internal_pairs {S : Set E}
    {ψ : ℝ × (E × E) → ℝ} {U : Set (ℝ × (E × E))}
    (hU : IsOpen U) (hψ : ContDiffOn ℝ ∞ ψ U) (e R : ℝ)
    (hdom : ∀ a∈sphere (0:E) 1, ∀ x∈S, (e,(a,x))∈U)
    (α₁ α₂ : Measure (DirectionSphere E)) (μ₁ μ₂ ν₁ ν₂ : Measure S)
    [IsFiniteMeasure α₁] [IsFiniteMeasure α₂] [IsFiniteMeasure μ₁] [IsFiniteMeasure μ₂]
    [IsFiniteMeasure ν₁] [IsFiniteMeasure ν₂]
    (β₁ β₂ : DirectionSphere E → ℂ) (b₁ b₂ c₁ c₂ : DirectionSphere E → S → ℂ)
    (hβ₁ : Measurable β₁) (hβ₂ : Measurable β₂)
    (hb₁ : Measurable (fun p : DirectionSphere E × S => b₁ p.1 p.2))
    (hb₂ : Measurable (fun p : DirectionSphere E × S => b₂ p.1 p.2))
    (hc₁ : Measurable (fun p : DirectionSphere E × S => c₁ p.1 p.2))
    (hc₂ : Measurable (fun p : DirectionSphere E × S => c₂ p.1 p.2))
    (hβ₁B : ∀ q, ‖β₁ q‖ ≤ 1) (hβ₂B : ∀ q, ‖β₂ q‖ ≤ 1)
    (hb₁B : ∀ q x, ‖b₁ q x‖ ≤ 1) (hb₂B : ∀ q x, ‖b₂ q x‖ ≤ 1)
    (hc₁B : ∀ q x, ‖c₁ q x‖ ≤ 1) (hc₂B : ∀ q x, ‖c₂ q x‖ ≤ 1)
    :
    actualGraphFourTransforms ψ e R (α₁.prod α₂) μ₁ μ₂ ν₁ ν₂
      (fun q => β₁ q.1*β₂ q.2) b₁ b₂ c₁ c₂ =
      ∫ x : ActualGraphPoints S, (∫ t in (1/4:ℝ)..4, (graphShellBump t:ℂ) *
        ((∫ q, actualGraphAngularPair ψ e R t β₁ b₁ c₁ x.1.1 x.1.2 q ∂α₁) *
         (∫ q, actualGraphAngularPair ψ e R t β₂ b₂ c₂ x.2.1 x.2.2 q ∂α₂)))
        ∂(μ₁.prod ν₁).prod (μ₂.prod ν₂) := by
  rw [actualGraphFourTransforms_radial_after_angles hU hψ e R hdom α₁ α₂ μ₁ μ₂ ν₁ ν₂
    β₁ β₂ b₁ b₂ c₁ c₂ hβ₁ hβ₂ hb₁ hb₂ hc₁ hc₂ hβ₁B hβ₂B hb₁B hb₂B hc₁B hc₂B]
  exact farQuadSwap_integral μ₁ μ₂ ν₁ ν₂ (fun x =>
     ∫ t in (1/4:ℝ)..4, (graphShellBump t:ℂ) *
        ((∫ q, actualGraphAngularPair ψ e R t β₁ b₁ c₁ x.1.1 x.1.2 q ∂α₁) *
         (∫ q, actualGraphAngularPair ψ e R t β₂ b₂ c₂ x.2.1 x.2.2 q ∂α₂)))
end
end Falconer
