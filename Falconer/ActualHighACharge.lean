import Falconer.ActualHighABLossEnnreal
open Set MeasureTheory Metric
open scoped ENNReal
namespace Falconer
noncomputable section

/-- The full fixed leading coefficient of the actual A result.
Every geometric and Fourier-envelope prefactor is retained. -/
def actualHighALeadingCharge (dim tags : ℕ) (sep geom gnom amp : ℝ≥0∞) : ℝ≥0∞ :=
  2*(ENNReal.ofReal ((2:ℝ)^dim)*(2*((tags:ℝ≥0∞)^2*
    (sep^2*(geom^2*(gnom^2*amp^2))))))

theorem actualHighALeadingCharge_finite (dim tags : ℕ) (sep geom gnom amp : ℝ≥0∞)
    (hsep:sep≠∞) (hgeom:geom≠∞) (hgnom:gnom≠∞) (hamp:amp≠∞) :
    actualHighALeadingCharge dim tags sep geom gnom amp≠∞ := by
  unfold actualHighALeadingCharge
  exact ENNReal.mul_ne_top (by norm_num) (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (ENNReal.mul_ne_top (by norm_num) (ENNReal.mul_ne_top (ENNReal.pow_ne_top (ENNReal.natCast_ne_top _))
      (ENNReal.mul_ne_top (ENNReal.pow_ne_top hsep) (ENNReal.mul_ne_top (ENNReal.pow_ne_top hgeom)
        (ENNReal.mul_ne_top (ENNReal.pow_ne_top hgnom) (ENNReal.pow_ne_top hamp)))))))

/-- Turn the exact nested A+B coefficient into the paid high single
band bound in the original positive shell ENNReal. -/
theorem actualHigh_AB_selected_loss
    (dim tags : ℕ) (sep geom gnom amp : ℝ≥0∞)
    (hsep:sep≠∞) (hgeom:geom≠∞) (hgnom:gnom≠∞) (hamp:amp≠∞)
    {R σ Bexp TA TB Ttarget H Cres : ℝ}
    (hR:1≤R) (hσ:0≤σ) (hZ:2≤R^σ)
    (hH:0≤H) (hCres:0≤Cres)
    (hPay:2*(actualHighALeadingCharge dim tags sep geom gnom amp).toReal≤R^σ)
    (hRes:Cres≤R^σ)
    (hTA:Ttarget+2*σ≤TA) (hTB:Ttarget+2*σ≤TB)
    {F : ℝ≥0∞}
    (hF:F≤2*(ENNReal.ofReal ((2:ℝ)^dim)*
      (2*((tags:ℝ≥0∞)^2*(sep^2*(geom^2*(gnom^2*(amp^2*
        ENNReal.ofReal (R^Bexp*(2*H)+R^(-TB)))))))))+
      ENNReal.ofReal (Cres*R^(-TA))) :
    F≤ENNReal.ofReal (R^(Bexp+σ)*H+R^(-Ttarget)) := by
  let C := actualHighALeadingCharge dim tags sep geom gnom amp
  have hC : C≠∞ := actualHighALeadingCharge_finite _ _ _ _ _ _ hsep hgeom hgnom hamp
  have hF' : F≤ENNReal.ofReal C.toReal*ENNReal.ofReal (R^Bexp*(2*H)+R^(-TB))+
      ENNReal.ofReal (Cres*R^(-TA)) := by
    rw [ENNReal.ofReal_toReal hC]
    convert hF using 1
    dsimp [C,actualHighALeadingCharge]
    ac_rfl
  exact actualHigh_AB_loss_combine_ennreal hR hσ hZ hH ENNReal.toReal_nonneg hCres hPay hRes hTA hTB hF'

end
end Falconer
