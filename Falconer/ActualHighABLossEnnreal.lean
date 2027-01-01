import Falconer.ActualHighABLossCombine
open Set MeasureTheory Metric
open scoped ENNReal
namespace Falconer
noncomputable section

/-- Same paid high A+B shell estimate in its original ENNReal form,
as required by the actual finite high-band sum. -/
theorem actualHigh_AB_loss_combine_ennreal {R σ Bexp TA TB Ttarget H Clead Cres : ℝ}
    (hR:1≤R) (hσ:0≤σ) (hZ:2≤R^σ)
    (hH:0≤H) (hClead:0≤Clead) (hCres:0≤Cres)
    (hLead:2*Clead≤R^σ) (hRes:Cres≤R^σ)
    (hTA:Ttarget+2*σ≤TA) (hTB:Ttarget+2*σ≤TB)
    {F : ℝ≥0∞}
    (hF:F≤ENNReal.ofReal Clead*ENNReal.ofReal (R^Bexp*(2*H)+R^(-TB))+
      ENNReal.ofReal (Cres*R^(-TA))) :
    F≤ENNReal.ofReal (R^(Bexp+σ)*H+R^(-Ttarget)) := by
  have hFin : F≠∞ := ne_top_of_le_ne_top
    (ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top,
      ENNReal.ofReal_ne_top⟩) hF
  rw [←ENNReal.ofReal_toReal hFin]
  exact ENNReal.ofReal_le_ofReal (actualHigh_AB_loss_combine hR hσ hZ hH hClead hCres hLead hRes hTA hTB hF)

end
end Falconer
