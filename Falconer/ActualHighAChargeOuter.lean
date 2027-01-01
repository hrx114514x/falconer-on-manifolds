import Falconer.ActualHighACharge
open Set MeasureTheory Metric
open scoped ENNReal
namespace Falconer
noncomputable section

/-- The actual high A theorem doubles both the angular term and the
stationary residual. Retain that outer factor two on the residual
instead of silently dropping it. -/
theorem actualHigh_AB_selected_loss_outer
    (dim tags : ℕ) (sep geom gnom amp : ℝ≥0∞)
    (hsep:sep≠∞) (hgeom:geom≠∞) (hgnom:gnom≠∞) (hamp:amp≠∞)
    {R σ Bexp TA TB Ttarget H Cres : ℝ}
    (hR:1≤R) (hσ:0≤σ) (hZ:2≤R^σ)
    (hH:0≤H) (hCres:0≤Cres)
    (hPay:2*(actualHighALeadingCharge dim tags sep geom gnom amp).toReal≤R^σ)
    (hRes:2*Cres≤R^σ)
    (hTA:Ttarget+2*σ≤TA) (hTB:Ttarget+2*σ≤TB)
    {F : ℝ≥0∞}
    (hF:F≤2*(ENNReal.ofReal ((2:ℝ)^dim)*
      (2*((tags:ℝ≥0∞)^2*(sep^2*(geom^2*(gnom^2*(amp^2*
        ENNReal.ofReal (R^Bexp*(2*H)+R^(-TB))))))))+
      ENNReal.ofReal (Cres*R^(-TA)))) :
    F≤ENNReal.ofReal (R^(Bexp+σ)*H+R^(-Ttarget)) := by
  have hF' := hF
  rw [mul_add] at hF'
  have he : 2*ENNReal.ofReal (Cres*R^(-TA))=ENNReal.ofReal ((2*Cres)*R^(-TA)) := by
    rw [mul_assoc,ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤2)]
    norm_num
  rw [he] at hF'
  exact actualHigh_AB_selected_loss dim tags sep geom gnom amp hsep hgeom hgnom hamp
    hR hσ hZ hH (by positivity) hPay hRes hTA hTB hF'
end
end Falconer
