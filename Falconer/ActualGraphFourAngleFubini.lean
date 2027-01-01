import Falconer.ActualGraphFourTransform
import Falconer.ActualRejectedPhysicalCap

open Set MeasureTheory Metric Filter
open scoped ContDiff ComplexConjugate ENNReal InnerProductSpace
namespace Falconer
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Fixed-angle pair factor: the actual scalar phase, cap cutoff and
row/column masks, for a fixed original spatial pair. -/
def actualGraphAngularPair {S : Set E} (ψ : ℝ × (E × E) → ℝ) (e R t : ℝ)
    (β : DirectionSphere E → ℂ) (b c : DirectionSphere E → S → ℂ)
    (x y : S) (q : DirectionSphere E) : ℂ :=
  Complex.exp (((((R*t)*(actualGraphPhysicalScalar ψ e q x -
    actualGraphPhysicalScalar ψ e q y):ℝ):ℂ)*Complex.I))*β q*b q x*conj (c q y)

theorem actualGraphAngularPair_norm_le {S : Set E} (ψ : ℝ × (E × E) → ℝ) (e R t : ℝ)
    (β : DirectionSphere E → ℂ) (b c : DirectionSphere E → S → ℂ)
    (hβ : ∀ q, ‖β q‖ ≤ 1) (hb : ∀ q x, ‖b q x‖ ≤ 1) (hc : ∀ q x, ‖c q x‖ ≤ 1)
    (x y : S) (q : DirectionSphere E) :
    ‖actualGraphAngularPair ψ e R t β b c x y q‖ ≤ 1 := by
  simp only [actualGraphAngularPair,norm_mul,Complex.norm_exp_ofReal_mul_I,one_mul,Complex.norm_conj]
  exact (mul_le_mul (mul_le_mul (hβ _) (hb _ _) (norm_nonneg _) zero_le_one) (hc _ _)
    (norm_nonneg _) (by positivity)).trans_eq (by norm_num)

theorem actualGraphFourKernel_factorized {S : Set E} (ψ : ℝ × (E × E) → ℝ) (e R : ℝ)
    (β₁ β₂ : DirectionSphere E → ℂ) (b₁ b₂ c₁ c₂ : DirectionSphere E → S → ℂ)
    (q : ActualGraphAngles E) (x : ActualGraphPoints S) (t : ℝ) :
    actualGraphFourKernel ψ e R (fun q => β₁ q.1*β₂ q.2) b₁ b₂ c₁ c₂ ((q,x),t) =
      (graphShellBump t:ℂ)*
        (actualGraphAngularPair ψ e R t β₁ b₁ c₁ x.1.1 x.2.1 q.1 *
         actualGraphAngularPair ψ e R t β₂ b₂ c₂ x.1.2 x.2.2 q.2) := by
  simp only [actualGraphFourKernel,actualGraphPairAmplitude,actualGraphAngularPair,map_mul,← Complex.exp_add]
  have h : ((((R*actualGraphScalarSum ψ e q.1 q.2 x.1.1 x.2.1 x.1.2 x.2.2:ℝ):ℂ)*Complex.I)*(t:ℂ)) =
    ((((R*t)*(actualGraphPhysicalScalar ψ e q.1 x.1.1-actualGraphPhysicalScalar ψ e q.1 x.2.1):ℝ):ℂ)*Complex.I) +
    ((((R*t)*(actualGraphPhysicalScalar ψ e q.2 x.1.2-actualGraphPhysicalScalar ψ e q.2 x.2.2):ℝ):ℂ)*Complex.I) := by
    dsimp [actualGraphScalarSum]; push_cast; ring
  rw [h,Complex.exp_add]
  ring

/-- Actual integration over both angular variables at a fixed original
four-point tuple and radial frequency. No angular measure approximation. -/
theorem actualGraphFourKernel_integral_angles {S : Set E}
    (ψ : ℝ × (E × E) → ℝ) (e R : ℝ)
    (α₁ α₂ : Measure (DirectionSphere E)) [SFinite α₁] [SFinite α₂]
    (β₁ β₂ : DirectionSphere E → ℂ) (b₁ b₂ c₁ c₂ : DirectionSphere E → S → ℂ)
    (x : ActualGraphPoints S) (t : ℝ) :
    (∫ q, actualGraphFourKernel ψ e R (fun q => β₁ q.1*β₂ q.2) b₁ b₂ c₁ c₂ ((q,x),t) ∂α₁.prod α₂) =
      (graphShellBump t:ℂ) *
        ((∫ q, actualGraphAngularPair ψ e R t β₁ b₁ c₁ x.1.1 x.2.1 q ∂α₁) *
         (∫ q, actualGraphAngularPair ψ e R t β₂ b₂ c₂ x.1.2 x.2.2 q ∂α₂)) := by
  simp_rw [actualGraphFourKernel_factorized]
  rw [integral_const_mul, integral_prod_mul]

/-- Held-pair Fubini for the actual sphere angles. All spatial points
and the radial variable remain in their original product measure. -/
theorem integral_held_pair_swap {A B C : Type*} [MeasurableSpace A] [MeasurableSpace B]
    [MeasurableSpace C] (α : Measure A) (β : Measure B) (γ : Measure C)
    [SFinite α] [SFinite β] [SFinite γ] (f : (A × B) × C → ℂ)
    (hi : Integrable f ((α.prod β).prod γ)) :
    (∫ z, f z ∂(α.prod β).prod γ) = ∫ p : B × C, ∫ a, f ((a,p.1),p.2) ∂α ∂β.prod γ := by
  let L : (A × B) × C ≃ᵐ A × (B × C) := MeasurableEquiv.prodAssoc
  let F : A × (B × C) → ℂ := fun p => f ((p.1,p.2.1),p.2.2)
  have hL := measurePreserving_prodAssoc α β γ
  have hF : Integrable F (α.prod (β.prod γ)) :=
    (hL.integrable_comp_emb L.measurableEmbedding).mp hi
  calc
    _ = ∫ p, F p ∂α.prod (β.prod γ) := hL.integral_comp L.measurableEmbedding F
    _ = ∫ a, ∫ p, F (a,p) ∂β.prod γ ∂α := integral_prod F hF
    _ = _ := integral_integral_swap hF

end
end Falconer
