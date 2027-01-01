import Falconer.ActualLiteralOuterGainSplit
open scoped ENNReal
namespace Falconer
noncomputable section
/-- Final original two-class outer shell exponent after the exact
nonunit A+B payment. The single reached split and A leading charge
consume one slack each; the original model root profile is zero.
All two-class rectangle charging remains outside this theorem. -/
theorem actualLiteralOuter_paid_shell_gain
    (A₁ A₂:ℕ→ℝ) (l β e:ℝ) (h:ℕ) {c N:ℕ} (hcN:c≤N) (hl:0≤l)
    (hA₁:A₁ 0=0) (hA₂:A₂ 0=0)
    (hpost:∀ j,c≤j→j≤N→β-e≤A₁ j ∧ β-e≤A₂ j)
    (hcost:min (profileIntervalCost A₁ c 0 c) (profileIntervalCost A₂ c 0 c)≤β+e)
    {R err σ loss₁ loss₂ Ttarget:ℝ} (hR:1≤R) (hβ:0<β)
    (d lossThreshold:ℕ)
    (hsmall:3*e+4*err+σ*((32*d+lossThreshold+4:ℕ):ℝ)+(loss₁+loss₂)/2≤β/4)
    (hT:Ttarget≥3*β/4) (hpay:(2:ℝ)≤R^(β/4))
    (F:ℝ≥0∞)
    (hF:F≤ENNReal.ofReal (R^(-A₁ c-A₂ c+min (profileIntervalCost A₁ c 0 c) (profileIntervalCost A₂ c 0 c)+
        4*err+σ*((32*d+lossThreshold+3:ℕ):ℝ))*
        R^((2*A₁ c-intervalPotential A₁ l h c N+loss₁+
          (2*A₂ c-intervalPotential A₂ l h c N+loss₂))/2+σ)+R^(-Ttarget))) :
    F≤ENNReal.ofReal (R^(-β/2)) := by
  let M := ENNReal.ofReal (R^((2*A₁ c-intervalPotential A₁ l h c N+loss₁+
        (2*A₂ c-intervalPotential A₂ l h c N+loss₂))/2+σ))
  let loss₀ := 4*err+σ*((32*d+lossThreshold+3:ℕ):ℝ)
  have hF' : F≤ENNReal.ofReal (R^(-(A₁ c-A₁ 0)-(A₂ c-A₂ 0)+
      min (profileIntervalCost A₁ c 0 c) (profileIntervalCost A₂ c 0 c)+loss₀))*M+
      ENNReal.ofReal (R^(-Ttarget)) := by
    rw [←ENNReal.ofReal_mul (by positivity),←ENNReal.ofReal_add (by positivity) (by positivity)]
    simpa only [hA₁,hA₂,sub_zero,loss₀,M,add_assoc] using hF
  have H := actualLiteralOuter_gain_with_split A₁ A₂ l β e h hcN hl hpost hcost
    hR M F (loss₀:=loss₀) (loss₁:=loss₁) (loss₂:=loss₂) (lossSplit:=σ) (Tloss:=Ttarget) le_rfl hF'
  exact H.trans (actualLiteralOuter_gain_additive_absorb hR hβ (by
    dsimp [loss₀]
    push_cast at hsmall ⊢
    linarith only [hsmall,hA₁,hA₂]) hT hpay)
end
end Falconer
