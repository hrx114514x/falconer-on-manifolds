import Falconer.ActualGraphFourTransform
import Falconer.ActualGraphRadialUniform

open Set MeasureTheory Metric Filter
open scoped ContDiff ENNReal
namespace Falconer
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Direct radial rejected edge for the actual original four transforms:
the whole physical graph kernel is integrated after Fubini. -/
theorem actualGraphFourTransforms_radial_rejection_uniform {ψ : ℝ × (E × E) → ℝ}
    {U : Set (ℝ × (E × E))} (hU : IsOpen U) (hψ : ContDiffOn ℝ ∞ ψ U)
    {I : Set ℝ} {S : Set E} (hI : IsCompact I) (hS : IsCompact S)
    (hcS : Convex ℝ S) (hdom : ∀ e∈I, ∀ a∈sphere (0:E) 1, ∀ x∈S, (e,(a,x))∈U) :
    ∃ M ≥ (0:ℝ), ∀ (α : Measure (ActualGraphAngles E)) (μ₁ μ₂ ν₁ ν₂ : Measure S)
      [IsFiniteMeasure α] [IsFiniteMeasure μ₁] [IsFiniteMeasure μ₂]
      [IsFiniteMeasure ν₁] [IsFiniteMeasure ν₂] (J : ℕ),
      ∀ e∈I, ∀ q₁₀ q₂₀ : DirectionSphere E,
      ∀ x₁₀ y₁₀ x₂₀ y₂₀ : S,
      ∀ (w : ActualGraphAngles E → ℂ) (b₁ b₂ c₁ c₂ : DirectionSphere E → S → ℂ),
      Measurable w →
      Measurable (fun p : DirectionSphere E × S => b₁ p.1 p.2) →
      Measurable (fun p : DirectionSphere E × S => b₂ p.1 p.2) →
      Measurable (fun p : DirectionSphere E × S => c₁ p.1 p.2) →
      Measurable (fun p : DirectionSphere E × S => c₂ p.1 p.2) →
      (∀ q, ‖w q‖ ≤ 1) → (∀ q x, ‖b₁ q x‖ ≤ 1) → (∀ q x, ‖b₂ q x‖ ≤ 1) →
      (∀ q x, ‖c₁ q x‖ ≤ 1) → (∀ q x, ‖c₂ q x‖ ≤ 1) →
      ∀ {R τ s ρ₁ ρ₂ δ₁ δ₂ : ℝ}, 0 < R → 0 < τ →
      0 ≤ s → 0 ≤ ρ₁ → 0 ≤ ρ₂ → 0 ≤ δ₁ → 0 ≤ δ₂ →
      ‖e • (x₁₀:E)-e • (y₁₀:E)‖≤ρ₁ →
      ‖e • (x₂₀:E)-e • (y₂₀:E)‖≤ρ₂ →
      M*(4*s+ρ₁*δ₁+ρ₂*δ₂)≤τ/2 →
      τ < |actualGraphScalarSum ψ e q₁₀ q₂₀ x₁₀ y₁₀ x₂₀ y₂₀| →
      (∀ᵐ z ∂α.prod ((μ₁.prod μ₂).prod (ν₁.prod ν₂)),
        dist z.1.1 q₁₀ ≤ δ₁ ∧ dist z.1.2 q₂₀ ≤ δ₂ ∧
        ‖e • (z.2.1.1:E)-e • (x₁₀:E)‖≤s ∧
        ‖e • (z.2.2.1:E)-e • (y₁₀:E)‖≤s ∧
        ‖e • (z.2.1.2:E)-e • (x₂₀:E)‖≤s ∧
        ‖e • (z.2.2.2:E)-e • (y₂₀:E)‖≤s) →
      ‖actualGraphFourTransforms ψ e R α μ₁ μ₂ ν₁ ν₂ w b₁ b₂ c₁ c₂‖ ≤
        (α.prod ((μ₁.prod μ₂).prod (ν₁.prod ν₂))).real univ*(graphRadialCutoffConstant J/(R*(τ/2))^J) := by
  obtain ⟨M,hM,HM⟩ := actualGraph_radial_rejection_kernel_uniform hU hψ hI hS hcS hdom
  refine ⟨M,hM,?_⟩
  intro α μ₁ μ₂ ν₁ ν₂ iα iμ₁ iμ₂ iν₁ iν₂ J
  let μ := α.prod ((μ₁.prod μ₂).prod (ν₁.prod ν₂))
  intro e he q₁₀ q₂₀ x₁₀ y₁₀ x₂₀ y₂₀ w b₁ b₂ c₁ c₂ hw hb₁ hb₂ hc₁ hc₂
    hwB hb₁B hb₂B hc₁B hc₂B R τ s ρ₁ ρ₂ δ₁ δ₂ hR hτ hs hρ₁ hρ₂ hδ₁ hδ₂ hpair₁ hpair₂ hbudget hfail hclose
  rw [actualGraphFourTransforms_eq_kernel_of_masks hU hψ e R (hdom e he) α μ₁ μ₂ ν₁ ν₂
    w b₁ b₂ c₁ c₂ hw hb₁ hb₂ hc₁ hc₂ hwB hb₁B hb₂B hc₁B hc₂B]
  have h := HM μ J e he q₁₀ q₂₀ x₁₀ y₁₀ x₂₀ y₂₀
    (fun z => z.1.1) (fun z => z.1.2) (fun z => z.2.1.1) (fun z => z.2.2.1)
    (fun z => z.2.1.2) (fun z => z.2.2.2)
    (fun z => actualGraphPairAmplitude w b₁ b₂ c₁ c₂ z.1 z.2)
    (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
    (actualGraphPairAmplitude_measurable w b₁ b₂ c₁ c₂ hw hb₁ hb₂ hc₁ hc₂)
    hR hτ hs hρ₁ hρ₂ hδ₁ hδ₂ (B := 1) zero_le_one
    (fun z => actualGraphPairAmplitude_norm_le w b₁ b₂ c₁ c₂ hwB hb₁B hb₂B hc₁B hc₂B z.1 z.2)
    hpair₁ hpair₂ hbudget hfail hclose
  rw [← Measure.prod_restrict,Measure.restrict_univ,one_mul] at h
  exact h
end
end Falconer
