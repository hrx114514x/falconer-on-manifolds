import Falconer.ActualFarCellEnergySum
import Falconer.ActualDescentLosses

open Set MeasureTheory
open scoped ENNReal BigOperators
namespace Falconer
noncomputable section

/-- After the exact coarse quadruple count and internal bin collision,
the original model-mass ratios pay all four endpoint denominators.
This is the far-state profile loss with the physical stationary
prefactor, radial width, and actual retained class branching cost. -/
theorem far_actual_profile_payment {R d v a b I A loss e K Ma Mb : ℝ}
    (hR : 1≤R) (hK : 0≤K) (hMa : 0<Ma) (hMb : 0≤Mb)
    (hA : A=I-d*(b-a)/2)
    (hmass : Mb/Ma ≤ R^(-I+e))
    (X Z : ℝ≥0∞)
    (hX : X ≤ ENNReal.ofReal (K*R^(2*I+loss)*R^(-(d-1)*(v-b))*
      Mb^4*R^(-(v-b))) * Z) :
    ENNReal.ofReal (R^(d*(v-a))/Ma^4)*X ≤
      ENNReal.ofReal (K*R^(-2*A+loss+4*e))*Z := by
  have hR' : 0<R := zero_lt_one.trans_le hR
  have hMpow : (Mb/Ma)^4 ≤ (R^(-I+e))^4 := by
    exact pow_le_pow_left₀ (div_nonneg hMb hMa.le) hmass _
  have hpre : 0≤R^(d*(v-a))/Ma^4 := by positivity
  apply (mul_le_mul_left' hX _).trans
  rw [← mul_assoc,← ENNReal.ofReal_mul hpre]
  apply mul_le_mul_right'
  apply ENNReal.ofReal_le_ofReal
  have he : R^(d*(v-a))/Ma^4 *
      (K*R^(2*I+loss)*R^(-(d-1)*(v-b))*Mb^4*R^(-(v-b))) =
      K*(R^(d*(v-a))*R^(-(d-1)*(v-b))*R^(-(v-b))*R^(2*I+loss))*(Mb/Ma)^4 := by
    rw [div_pow]
    ring
  rw [he]
  calc
    _ ≤ K*(R^(d*(v-a))*R^(-(d-1)*(v-b))*R^(-(v-b))*R^(2*I+loss)) *
        (R^(-I+e))^4 := by
      exact mul_le_mul_of_nonneg_left hMpow (by positivity)
    _ = _ := by
      rw [← Real.rpow_natCast,← Real.rpow_mul hR'.le]
      have hcomb : R^(2*I+loss)*R^((-I+e)*4) = R^(-4*I+2*I+(loss+4*e)) := by
        rw [← Real.rpow_add hR']
        congr 1
        ring
      calc
        _ = K*(R^(d*(v-a))*R^(-(d-1)*(v-b))*R^(-(v-b))*
            (R^(2*I+loss)*R^((-I+e)*4))) := by push_cast; ring
        _ = _ := by
          rw [hcomb,far_transition_normalization hR' d v a b I A (loss+4*e) hA]
          congr 2 <;> ring
end
end Falconer
