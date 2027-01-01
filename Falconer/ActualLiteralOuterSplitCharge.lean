import Falconer.ActualLiteralNamedFullNear
import Falconer.ActualBDegreeProfilePacket
open scoped ENNReal
namespace Falconer
noncomputable section
variable {E V : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
/-- Pay both actual reached-word lists by the one fixed slack factor.
The same outer mixed-energy bound uses this ENNReal charge exactly,
without a second loss for choosing subwords. -/
theorem actualLiteralOuter_split_charge
    (u w:ActualLiteralLiftedEndpoint E V) (mOrder:ℕ)
    (hu:u.word.length ≤ mOrder) (hw:w.word.length ≤ mOrder)
    {R σ CW:ℝ} (hR:1≤R) (hCW:0≤CW)
    (hPay:((2:ℝ)^mOrder*(2:ℝ)^mOrder)^2*(CW*CW)^2≤R^σ) :
    actualLiteralLiftedSplitCost u w (ENNReal.ofReal CW) (ENNReal.ofReal CW)≤ENNReal.ofReal (R^σ) := by
  have hfinite : actualLiteralLiftedSplitCost u w (ENNReal.ofReal CW) (ENNReal.ofReal CW)≠∞ := by
    unfold actualLiteralLiftedSplitCost
    apply ENNReal.mul_ne_top <;> apply ENNReal.pow_ne_top <;>
      apply ENNReal.mul_ne_top <;> simp
  rw [←ENNReal.ofReal_toReal hfinite]
  apply ENNReal.ofReal_le_ofReal
  unfold actualLiteralLiftedSplitCost
  simp only [ENNReal.toReal_mul,ENNReal.toReal_pow,ENNReal.toReal_natCast,ENNReal.toReal_ofNat,
    ENNReal.toReal_ofReal hCW,endpointWordSplits_length,Nat.cast_pow,Nat.cast_ofNat]
  exact actualB_reached_charge_bound hR hCW mOrder _ _ hu hw hPay
end
end Falconer
