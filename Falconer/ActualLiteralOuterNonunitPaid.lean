import Falconer.ActualHighACharge
import Falconer.ActualLiteralOuterNonunitScale
open Set MeasureTheory
open scoped ENNReal
namespace Falconer
noncomputable section
/-- Exact outer A+B nonunit scale cancellation and fixed-factor
payment. Main profile gain is not charged for the arbitrary
physical parent normalization; only both explicit residual costs
contain P^d, as they should. -/
theorem actualLiteralOuter_AB_nonunit_paid
    (dim tags:ℕ) (sep geom gnom amp:ℝ≥0∞)
    (hsep:sep≠∞) (hgeom:geom≠∞) (hgnom:gnom≠∞) (hamp:amp≠∞)
    {R P σ Bexp H Berr Aerr TB TA Ttarget:ℝ}
    (hR:1≤R) (hP:0<P) (hσ:0≤σ) (hZ:2≤R^σ)
    (hH:0≤H) (hBerr:0≤Berr) (hAerr:0≤Aerr)
    (hLead:2*(actualHighALeadingCharge dim tags sep geom gnom amp).toReal≤R^σ)
    (hBres:P^((dim+1):ℕ)*Berr≤R^(-TB))
    (hAres:2*P^((dim+1):ℕ)*Aerr≤R^(-TA))
    (hTA:Ttarget+2*σ≤TA) (hTB:Ttarget+2*σ≤TB)
    (F:ℝ≥0∞)
    (hF:ENNReal.ofReal (P^(-(dim:ℝ)-1))*F≤
      actualHighALeadingCharge dim tags sep geom gnom amp*
        ENNReal.ofReal (P^(-((dim+1:ℕ):ℝ))*R^Bexp*H+Berr)+ENNReal.ofReal (2*Aerr)) :
    F≤ENNReal.ofReal (R^(Bexp+σ)*H+R^(-Ttarget)) := by
  let C := actualHighALeadingCharge dim tags sep geom gnom amp
  have hC : C≠∞ := actualHighALeadingCharge_finite _ _ _ _ _ _ hsep hgeom hgnom hamp
  have hF' : ENNReal.ofReal (P^(-(dim:ℝ)-1))*F≤
      ENNReal.ofReal C.toReal*ENNReal.ofReal (P^(-((dim+1:ℕ):ℝ))*R^Bexp*H+Berr)+
      ENNReal.ofReal (2*Aerr) := by
    rw [ENNReal.ofReal_toReal hC]
    exact hF
  have hPinv : P^((dim+1):ℕ)*P^(-(dim:ℝ)-1)=1 := by
    rw [←Real.rpow_natCast,←Real.rpow_add hP]
    simp
  have hPinv' : P^((dim+1):ℕ)*P^(-((dim+1:ℕ):ℝ))=1 := by
    rw [←Real.rpow_natCast,←Real.rpow_add hP,add_neg_cancel,Real.rpow_zero]
  have hF'' := mul_le_mul_left' hF' (ENNReal.ofReal (P^((dim+1):ℕ)))
  rw [←mul_assoc,←ENNReal.ofReal_mul (by positivity),hPinv,ENNReal.ofReal_one,one_mul,mul_add] at hF''
  have hmul : P^((dim+1):ℕ)*(P^(-((dim+1:ℕ):ℝ))*R^Bexp*H+Berr)=R^Bexp*H+P^((dim+1):ℕ)*Berr := by
    rw [mul_add,←mul_assoc,←mul_assoc,hPinv',one_mul]
  rw [show ENNReal.ofReal (P^((dim+1):ℕ))*(ENNReal.ofReal C.toReal*
      ENNReal.ofReal (P^(-((dim+1:ℕ):ℝ))*R^Bexp*H+Berr))=
      ENNReal.ofReal C.toReal*ENNReal.ofReal (R^Bexp*H+P^((dim+1):ℕ)*Berr) by
    rw [←mul_assoc,mul_comm (ENNReal.ofReal (P^((dim+1):ℕ))),mul_assoc,←ENNReal.ofReal_mul (by positivity),hmul],
      ←ENNReal.ofReal_mul (by positivity)] at hF''
  have hFfinal : F≤ENNReal.ofReal C.toReal*ENNReal.ofReal (R^Bexp*(2*H)+R^(-TB))+
      ENNReal.ofReal (1*R^(-TA)) := by
    refine hF''.trans (add_le_add ?_ ?_)
    · rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg]
      exact mul_le_mul_left' (ENNReal.ofReal_le_ofReal (add_le_add
        (mul_le_mul_of_nonneg_left (by linarith) (by positivity)) hBres)) _
    · rw [←ENNReal.ofReal_mul (by positivity)]
      apply ENNReal.ofReal_le_ofReal
      nlinarith only [hAres]
  exact actualHigh_AB_loss_combine_ennreal hR hσ hZ hH ENNReal.toReal_nonneg zero_le_one hLead (Real.one_le_rpow hR hσ) hTA hTB hFfinal
end
end Falconer
