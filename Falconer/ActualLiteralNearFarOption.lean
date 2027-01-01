import Falconer.ActualLiteralNamedFullSelectPair
import Falconer.ActualLiteralNamedNearProfile

open Set MeasureTheory Metric
open scoped ENNReal BigOperators
namespace Falconer
noncomputable section
open Classical
variable {E V : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {d N : ℕ}

/-- The actual near/far branch, for either a raw or lifted angular
state. The optional far child must be a genuine globally good
positive D state. If the entire far remainder is error-only, retain
the actual near child with no fictitious second state. -/
theorem actualLiteralLocalWitness.near_far_option
    (ctx : ActualLiteralNamedContext E d N) (good : ActualLiteralFullState E V d→Prop)
    (R err common expensive Far lossNear lossFar η : ℝ) (hR : 0<R)
    (x y : ActualLiteralAdmissible E V d good)
    (hn : ActualNamedStep ctx.profile ctx.q ctx.s N x.val.frame y.val.frame .near)
    (hLossN : 0≤lossNear) (hLossF : 0≤lossFar) (hη : 0≤η) (htwo : 2≤R^η)
    (hcostN : lossNear+η≤common+expensive) (hcostF : lossFar+η≤common+expensive)
    (hNear : ctx.fullEnergy x.val≤R^(-2*(ctx.profile y.val.frame.start-ctx.profile x.val.frame.start)+lossNear)*ctx.fullEnergy y.val+Far)
    (hFar : Far≤err∨∃ z : ActualLiteralAdmissible E V d good,
      ActualNamedStep ctx.profile ctx.q ctx.s N x.val.frame z.val.frame .far ∧
        Far≤R^(-2*(ctx.profile z.val.frame.start-ctx.profile x.val.frame.start)+lossFar)*ctx.fullEnergy z.val+err) :
    Nonempty (ActualLiteralLocalWitness ctx good R err common expensive x) := by
  have hn' : ctx.fullEnergy x.val≤R^(actualLiteralRawExponent ctx x.val y.val .near lossNear)*ctx.fullEnergy y.val+Far := by
    simpa [actualLiteralRawExponent,actualNamedStepCost] using hNear
  rcases hFar with H|⟨z,hz,H⟩
  · refine ⟨actualLiteralLocalWitness.single ctx good R err common expensive x y .near lossNear hLossN hn
      (hn'.trans (add_le_add_left H _)) (fun h=>by cases h) (fun _=>by linarith)⟩
  · have hz' : Far≤R^(actualLiteralRawExponent ctx x.val z.val .far lossFar)*ctx.fullEnergy z.val+err := by
      simpa [actualLiteralRawExponent,actualNamedStepCost] using H
    have hpay : ctx.fullEnergy x.val≤R^(actualLiteralRawExponent ctx x.val y.val .near lossNear)*ctx.fullEnergy y.val+
        R^(actualLiteralRawExponent ctx x.val z.val .far lossFar)*ctx.fullEnergy z.val+err := by
      exact hn'.trans ((add_le_add_left hz' _).trans_eq (by ring))
    exact actualLiteralLocalWitness.select_pair ctx good R err common expensive hR x y z .near .far
      lossNear lossFar η hLossN hLossF hη htwo hn hz hpay
      (fun h=>by cases h) (fun _=>hcostN) (fun h=>by cases h) (fun _=>hcostF)

/-- Convert the actual ENNReal H payment to the common local option
witness, with the exact selected child energy. This is the shared
assembly used by both raw and genuinely lifted near outputs. -/
theorem actualLiteralLocalWitness.near_far_shell_option
    (ctx : ActualLiteralNamedContext E d N) (good : ActualLiteralFullState E V d→Prop)
    (R err common expensive Far Ncoef lossNear lossFar η : ℝ) (hR : 0<R)
    (x y : ActualLiteralAdmissible E V d good)
    (hn : ActualNamedStep ctx.profile ctx.q ctx.s N x.val.frame y.val.frame .near)
    (hLossN : 0≤lossNear) (hLossF : 0≤lossFar) (hη : 0≤η) (htwo : 2≤R^η)
    (hcostN : lossNear+η≤common+expensive) (hcostF : lossFar+η≤common+expensive)
    (hFar₀ : 0≤Far) (hNcoef : 0≤Ncoef)
    (hcoef : Ncoef≤R^(-2*(ctx.profile y.val.frame.start-ctx.profile x.val.frame.start)+lossNear))
    (Energy : ℝ≥0∞) (hEnergy : ctx.fullEnergy x.val=Energy.toReal)
    (hNear : Energy≤ENNReal.ofReal (Ncoef*ctx.fullEnergy y.val+Far))
    (hFar : Far≤err∨∃ z : ActualLiteralAdmissible E V d good,
      ActualNamedStep ctx.profile ctx.q ctx.s N x.val.frame z.val.frame .far ∧
        Far≤R^(-2*(ctx.profile z.val.frame.start-ctx.profile x.val.frame.start)+lossFar)*ctx.fullEnergy z.val+err) :
    Nonempty (ActualLiteralLocalWitness ctx good R err common expensive x) := by
  have H := ENNReal.toReal_mono ENNReal.ofReal_ne_top hNear
  rw [ENNReal.toReal_ofReal (add_nonneg (mul_nonneg hNcoef (ctx.fullEnergy_nonneg _)) hFar₀),←hEnergy] at H
  exact actualLiteralLocalWitness.near_far_option ctx good R err common expensive Far lossNear lossFar η hR x y hn hLossN hLossF hη htwo hcostN hcostF
    (H.trans (add_le_add_right (mul_le_mul_of_nonneg_right hcoef (ctx.fullEnergy_nonneg _)) _)) hFar

end
end Falconer
