import Falconer.ActualOuterNamedAngular
import Falconer.ActualOuterProfileGain
open Set MeasureTheory
open scoped ENNReal
namespace Falconer
noncomputable section
/-- Actual cross-class B gain when the mixed H has already been paid
by the exact two reached-word decompositions. The two original
profile increments are retained separately; only their starting
values are zero for the normalized original class model. -/
theorem actualLiteralOuter_gain_with_split
    (A₁ A₂:ℕ→ℝ) (l β e:ℝ) (h:ℕ) {c N:ℕ} (hcN:c≤N) (hl:0≤l)
    (hpost:∀ j,c≤j→j≤N→β-e≤A₁ j ∧ β-e≤A₂ j)
    (hcost:min (profileIntervalCost A₁ c 0 c) (profileIntervalCost A₂ c 0 c)≤β+e)
    {R loss₀ loss₁ loss₂ lossSplit Tloss:ℝ} (hR:1≤R)
    (M T:ℝ≥0∞)
    (hM:M≤ENNReal.ofReal (R^((2*A₁ c-intervalPotential A₁ l h c N+loss₁+
      (2*A₂ c-intervalPotential A₂ l h c N+loss₂))/2+lossSplit)))
    (hT:T≤ENNReal.ofReal (R^(-(A₁ c-A₁ 0)-(A₂ c-A₂ 0)+
      min (profileIntervalCost A₁ c 0 c) (profileIntervalCost A₂ c 0 c)+loss₀))*M+
        ENNReal.ofReal (R^(-Tloss))) :
    T≤ENNReal.ofReal (R^(-β+3*e+A₁ 0+A₂ 0+loss₀+(loss₁+loss₂)/2+lossSplit))+
      ENNReal.ofReal (R^(-Tloss)) := by
  obtain ⟨hV₁,hV₂⟩ := actual_outer_profile_potentials A₁ A₂ l β e h hcN hl hpost
  have hRp:0<R := zero_lt_one.trans_le hR
  refine hT.trans (add_le_add_right ((mul_le_mul_left' hM _).trans ?_) _)
  rw [←ENNReal.ofReal_mul (by positivity),←Real.rpow_add hRp]
  exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_exponent_le hR (by linarith only [hV₁,hV₂,hcost]))
/-- Once all fixed analytic costs and the original two-class
descent/split losses fit one strict margin, the genuine additive
remainder is paid by a spare negative exponent. -/
theorem actualLiteralOuter_gain_additive_absorb
    {R β e A₀ B₀ loss₀ loss₁ loss₂ lossSplit Tloss : ℝ}
    (hR:1≤R) (hβ:0<β)
    (hcost:3*e+A₀+B₀+loss₀+(loss₁+loss₂)/2+lossSplit≤β/4)
    (hT:Tloss≥3*β/4) (hpay:(2:ℝ)≤R^(β/4)) :
    ENNReal.ofReal (R^(-β+3*e+A₀+B₀+loss₀+(loss₁+loss₂)/2+lossSplit))+
      ENNReal.ofReal (R^(-Tloss))≤ENNReal.ofReal (R^(-β/2)) := by
  have hRp:0<R := zero_lt_one.trans_le hR
  rw [←ENNReal.ofReal_add (by positivity) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  calc
    _ ≤ R^(-(3*β/4))+R^(-(3*β/4)) := add_le_add
      (Real.rpow_le_rpow_of_exponent_le hR (by linarith)) (Real.rpow_le_rpow_of_exponent_le hR (by linarith))
    _ = 2*R^(-(3*β/4)) := by ring
    _ ≤ R^(β/4)*R^(-(3*β/4)) := mul_le_mul_of_nonneg_right hpay (by positivity)
    _ = R^(-β/2) := by rw [←Real.rpow_add hRp]; congr 1; ring
end
end Falconer
