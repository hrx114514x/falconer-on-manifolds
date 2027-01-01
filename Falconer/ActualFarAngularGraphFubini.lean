import Falconer.ActualGraphFourAngleFubini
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
theorem actualGraphFourTransforms_radial_after_angles {S : Set E}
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
        ((∫ q, actualGraphAngularPair ψ e R t β₁ b₁ c₁ x.1.1 x.2.1 q ∂α₁) *
         (∫ q, actualGraphAngularPair ψ e R t β₂ b₂ c₂ x.1.2 x.2.2 q ∂α₂)))
        ∂(μ₁.prod μ₂).prod (ν₁.prod ν₂) := by
  let w (q : ActualGraphAngles E) := β₁ q.1*β₂ q.2
  have hw : Measurable w := (hβ₁.comp measurable_fst).mul (hβ₂.comp measurable_snd)
  have hwB : ∀ q, ‖w q‖≤1 := fun q => by
    rw [show w q = β₁ q.1*β₂ q.2 from rfl,norm_mul]
    exact (mul_le_mul (hβ₁B _) (hβ₂B _) (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)
  change actualGraphFourTransforms ψ e R (α₁.prod α₂) μ₁ μ₂ ν₁ ν₂ w b₁ b₂ c₁ c₂ = _
  rw [actualGraphFourTransforms_eq_kernel_of_masks hU hψ e R hdom (α₁.prod α₂)
    μ₁ μ₂ ν₁ ν₂ w b₁ b₂ c₁ c₂ hw hb₁ hb₂ hc₁ hc₂ hwB hb₁B hb₂B hc₁B hc₂B]
  let F := actualGraphFourKernel ψ e R w b₁ b₂ c₁ c₂
  let α := α₁.prod α₂
  let μ := (μ₁.prod μ₂).prod (ν₁.prod ν₂)
  let ρ := volume.restrict (Ioc (1/4:ℝ) 4)
  have hMeas := actualGraphFourKernel_measurable hU hψ e R hdom w b₁ b₂ c₁ c₂ hw hb₁ hb₂ hc₁ hc₂
  have hF : Integrable F ((α.prod μ).prod ρ) := by
    exact (integrable_const (1:ℝ)).mono' hMeas.aestronglyMeasurable
      (Filter.Eventually.of_forall (actualGraphFourKernel_norm_le ψ e R w b₁ b₂ c₁ c₂ hwB hb₁B hb₂B hc₁B hc₂B))
  rw [integral_held_pair_swap α μ ρ F hF]
  let L : (ActualGraphAngles E × ActualGraphPoints S) × ℝ ≃ᵐ
      ActualGraphAngles E × (ActualGraphPoints S × ℝ) := MeasurableEquiv.prodAssoc
  have hL := measurePreserving_prodAssoc α μ ρ
  let K := fun p : ActualGraphAngles E × (ActualGraphPoints S × ℝ) => F ((p.1,p.2.1),p.2.2)
  have hK : Integrable K (α.prod (μ.prod ρ)) :=
    (hL.integrable_comp_emb L.measurableEmbedding).mp hF
  have Hi : Integrable (fun p : ActualGraphPoints S×ℝ => ∫ q, K (q,p) ∂α) (μ.prod ρ) :=
    hK.integral_prod_right
  rw [integral_prod _ Hi]
  apply integral_congr_ae
  filter_upwards [] with x
  rw [intervalIntegral.integral_of_le (by norm_num)]
  apply integral_congr_ae
  filter_upwards [] with t
  exact actualGraphFourKernel_integral_angles ψ e R α₁ α₂ β₁ β₂ b₁ b₂ c₁ c₂ x t
end
end Falconer
