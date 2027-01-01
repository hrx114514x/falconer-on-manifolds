import Falconer.ActualLiteralNamedFullHighA
open Set MeasureTheory Metric
open scoped ENNReal
namespace Falconer
noncomputable section

/-- The exact real loss combination for the actual selected high A+B
shell. The factor two from the continuous actual child choice and both
arbitrary-order remainders are paid explicitly by one slack exponent. -/
theorem actualHigh_AB_loss_combine {R σ Bexp TA TB Ttarget H Clead Cres : ℝ}
    (hR:1≤R) (hσ:0≤σ) (hZ:2≤R^σ)
    (hH:0≤H) (hClead:0≤Clead) (hCres:0≤Cres)
    (hLead:2*Clead≤R^σ) (hRes:Cres≤R^σ)
    (hTA:Ttarget+2*σ≤TA) (hTB:Ttarget+2*σ≤TB)
    {F : ℝ≥0∞}
    (hF:F≤ENNReal.ofReal Clead*ENNReal.ofReal (R^Bexp*(2*H)+R^(-TB))+
      ENNReal.ofReal (Cres*R^(-TA))) :
    F.toReal≤R^(Bexp+σ)*H+R^(-Ttarget) := by
  have hRp : 0<R := zero_lt_one.trans_le hR
  have hClead' : Clead≤R^σ := by linarith only [hClead,hLead]
  have hr₁ : 0≤R^Bexp*(2*H)+R^(-TB) := by positivity
  have hr₂ : 0≤Cres*R^(-TA) := by positivity
  have hFin : (ENNReal.ofReal Clead*ENNReal.ofReal (R^Bexp*(2*H)+R^(-TB))+
      ENNReal.ofReal (Cres*R^(-TA)))≠∞ :=
    ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top,
      ENNReal.ofReal_ne_top⟩
  have Hreal := ENNReal.toReal_mono hFin hF
  rw [ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top) ENNReal.ofReal_ne_top,
    ENNReal.toReal_mul,ENNReal.toReal_ofReal hClead,ENNReal.toReal_ofReal hr₁,ENNReal.toReal_ofReal hr₂] at Hreal
  refine Hreal.trans ?_
  have hmain : Clead*(R^Bexp*(2*H))≤R^(Bexp+σ)*H := by
    calc
      _ = R^Bexp*((2*Clead)*H) := by ring
      _ ≤ R^Bexp*(R^σ*H) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hLead hH) (by positivity)
      _ = _ := by rw [←mul_assoc,←Real.rpow_add hRp]
  have htailB : Clead*R^(-TB)≤R^(-Ttarget-σ) := by
    calc
      _ ≤ R^σ*R^(-TB) := mul_le_mul_of_nonneg_right hClead' (by positivity)
      _ = R^(σ-TB) := by rw [←Real.rpow_add hRp,sub_eq_add_neg]
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hR (by linarith only [hTB])
  have htailA : Cres*R^(-TA)≤R^(-Ttarget-σ) := by
    calc
      _ ≤ R^σ*R^(-TA) := mul_le_mul_of_nonneg_right hRes (by positivity)
      _ = R^(σ-TA) := by rw [←Real.rpow_add hRp,sub_eq_add_neg]
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hR (by linarith only [hTA])
  have htail : 2*R^(-Ttarget-σ)≤R^(-Ttarget) := by
    rw [sub_eq_add_neg,Real.rpow_add hRp,Real.rpow_neg hRp.le σ]
    calc
      _ = (2/R^σ)*R^(-Ttarget) := by ring
      _ ≤ 1*R^(-Ttarget) := mul_le_mul_of_nonneg_right ((div_le_one (by positivity)).mpr hZ) (by positivity)
      _ = _ := one_mul _
  linarith only [hmain,htailB,htailA,htail,mul_add Clead (R^Bexp*(2*H)) (R^(-TB))]

end
end Falconer
