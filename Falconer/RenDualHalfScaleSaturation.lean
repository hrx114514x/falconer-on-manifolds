import Falconer.RenGraphCommonPairBounds

namespace Falconer
noncomputable section

/-- The improved dual weak estimate at both half scales, combined
with the same-edge product inequality and a local degree floor,
forces the coarse degree to saturate at the angular exponent. -/
theorem ren_dual_half_scale_saturation
    {Δ q γ Dc Dz D Tc Tz T L U Wc Wz a : ℝ}
    (hΔ : 0<Δ) (hγ : 0<γ) (hDc : 0<Dc) (hDz : 0<Dz) (hD : 0<D)
    (hTc : 0≤Tc) (hTz : 0≤Tz) (hL : 0≤L) (hU : 0≤U)
    (hWc : 0≤Wc) (hWz : 0≤Wz) (ha : 0<a)
    (hproduct : Tc*Tz*D≤L*T*Dc*Dz)
    (hglobal : T≤U*D*Δ^(-2*q))
    (hcoarse : Dc*Δ^(-q)*(Dc*Δ^q)^γ≤Wc*Tc)
    (hzoom : Dz*Δ^(-q)*(Dz*Δ^q)^γ≤Wz*Tz)
    (hfloor : a≤Dz*Δ^q) :
    Dc*Δ^q≤(Wc*Wz*L*U*a^(-γ))^(1/γ) := by
  let X := Dc*Δ^q
  let Y := Dz*Δ^q
  have hX : 0<X := by dsimp [X]; positivity
  have hY : 0<Y := by dsimp [Y]; positivity
  have hc := mul_le_mul hcoarse hzoom (by positivity) (by positivity)
  have hp : Tc*Tz≤L*U*Dc*Dz*Δ^(-2*q) := by
    apply le_of_mul_le_mul_right _ hD
    calc
      _ ≤ _ := hproduct
      _ ≤ L*(U*D*Δ^(-2*q))*Dc*Dz := by gcongr
      _ = _ := by ring
  have hh := hc.trans (show (Wc*Tc)*(Wz*Tz)≤Wc*Wz*(L*U*Dc*Dz*Δ^(-2*q)) from by
    rw [show (Wc*Tc)*(Wz*Tz)=Wc*Wz*(Tc*Tz) by ring]
    exact mul_le_mul_of_nonneg_left hp (mul_nonneg hWc hWz))
  have hpow : Δ^(-q)*Δ^(-q)=Δ^(-2*q) := by rw [←Real.rpow_add hΔ]; congr 1; ring
  change Dc*Δ^(-q)*X^γ*(Dz*Δ^(-q)*Y^γ)≤_ at hh
  rw [show Dc*Δ^(-q)*X^γ*(Dz*Δ^(-q)*Y^γ)=(X^γ*Y^γ)*(Dc*Dz*(Δ^(-q)*Δ^(-q))) by ring,hpow] at hh
  have hcancel : X^γ*Y^γ≤Wc*Wz*L*U := by
    apply le_of_mul_le_mul_right _ (show 0<Dc*Dz*Δ^(-2*q) by positivity)
    exact hh.trans_eq (by ring)
  have hf := Real.rpow_le_rpow ha.le hfloor hγ.le
  have hbound : X^γ≤Wc*Wz*L*U*a^(-γ) := by
    apply le_of_mul_le_mul_right _ (Real.rpow_pos_of_pos ha γ)
    calc
      _ ≤ X^γ*Y^γ := mul_le_mul_of_nonneg_left hf (Real.rpow_nonneg hX.le _)
      _ ≤ _ := hcancel
      _ = _ := by rw [show (Wc*Wz*L*U*a^(-γ))*a^γ=(Wc*Wz*L*U)*(a^(-γ)*a^γ) by ring,←Real.rpow_add ha,neg_add_cancel,Real.rpow_zero,mul_one]
  have hz := Real.rpow_le_rpow (Real.rpow_nonneg hX.le _) hbound (one_div_nonneg.mpr hγ.le)
  rw [←Real.rpow_mul hX.le,show γ*(1/γ)=1 by field_simp,Real.rpow_one] at hz
  exact hz

end
end Falconer
