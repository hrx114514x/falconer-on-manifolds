import Falconer.ActualLiteralNamedFullWitnessConstruct

open Set MeasureTheory Metric
open scoped ENNReal BigOperators
namespace Falconer
noncomputable section
open Classical
variable {E V : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {d N : ℕ}

/-- A mixed low/high parent must not charge the high exceptional
loss to a low path. Select the actual larger *weighted* child
instead, paying only a factor two, and retain the selected
branch-specific loss. This gives the required common-vs-expensive
path accounting without assigning the maximum a synthetic state. -/
theorem actualLiteralLocalWitness.select_pair
    (ctx : ActualLiteralNamedContext E d N) (good : ActualLiteralFullState E V d→Prop)
    (R err common expensive : ℝ) (hR : 0<R)
    (x y z : ActualLiteralAdmissible E V d good)
    (k₁ k₂ : FalconerStep) (loss₁ loss₂ η : ℝ)
    (hloss₁ : 0≤loss₁) (hloss₂ : 0≤loss₂) (hη : 0≤η) (htwo : 2≤R^η)
    (hframe₁ : ActualNamedStep ctx.profile ctx.q ctx.s N x.val.frame y.val.frame k₁)
    (hframe₂ : ActualNamedStep ctx.profile ctx.q ctx.s N x.val.frame z.val.frame k₂)
    (hpay : ctx.fullEnergy x.val≤R^(actualLiteralRawExponent ctx x.val y.val k₁ loss₁)*ctx.fullEnergy y.val+
      R^(actualLiteralRawExponent ctx x.val z.val k₂ loss₂)*ctx.fullEnergy z.val+err)
    (hlo₁ : k₁=.low→loss₁+η≤common) (hhi₁ : k₁≠.low→loss₁+η≤common+expensive)
    (hlo₂ : k₂=.low→loss₂+η≤common) (hhi₂ : k₂≠.low→loss₂+η≤common+expensive) :
    Nonempty (ActualLiteralLocalWitness ctx good R err common expensive x) := by
  let T₁ := R^(actualLiteralRawExponent ctx x.val y.val k₁ loss₁)*ctx.fullEnergy y.val
  let T₂ := R^(actualLiteralRawExponent ctx x.val z.val k₂ loss₂)*ctx.fullEnergy z.val
  have hpay' : ctx.fullEnergy x.val≤T₁+T₂+err := hpay
  have h₁ : 0≤T₁ := mul_nonneg (Real.rpow_nonneg hR.le _) (ctx.fullEnergy_nonneg _)
  have h₂ : 0≤T₂ := mul_nonneg (Real.rpow_nonneg hR.le _) (ctx.fullEnergy_nonneg _)
  by_cases h : T₁≤T₂
  · have H : ctx.fullEnergy x.val≤R^(actualLiteralRawExponent ctx x.val z.val k₂ (loss₂+η))*ctx.fullEnergy z.val+err := by
      calc
        _ ≤ 2*T₂+err := hpay'.trans (by linarith)
        _ ≤ R^η*T₂+err := add_le_add_right (mul_le_mul_of_nonneg_right htwo h₂) err
        _ = _ := by
          dsimp [T₂]
          rw [←mul_assoc,←Real.rpow_add hR]
          congr 2
          unfold actualLiteralRawExponent
          ring
    exact ⟨actualLiteralLocalWitness.single ctx good R err common expensive x z k₂ (loss₂+η)
      (add_nonneg hloss₂ hη) hframe₂ H hlo₂ hhi₂⟩
  · have H : ctx.fullEnergy x.val≤R^(actualLiteralRawExponent ctx x.val y.val k₁ (loss₁+η))*ctx.fullEnergy y.val+err := by
      calc
        _ ≤ 2*T₁+err := hpay'.trans (by linarith)
        _ ≤ R^η*T₁+err := add_le_add_right (mul_le_mul_of_nonneg_right htwo h₁) err
        _ = _ := by
          dsimp [T₁]
          rw [←mul_assoc,←Real.rpow_add hR]
          congr 2
          unfold actualLiteralRawExponent
          ring
    exact ⟨actualLiteralLocalWitness.single ctx good R err common expensive x y k₁ (loss₁+η)
      (add_nonneg hloss₁ hη) hframe₁ H hlo₁ hhi₁⟩

end
end Falconer
