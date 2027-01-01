import Falconer.RenGraphCommonPairBounds

namespace Falconer
noncomputable section

/-- The zoom weak estimate bounds the actual number of coarse tubes
in terms of coarse degree, using the same ratio, with no coarse
growth assumption. -/
theorem ren_dual_half_scale_tube_upper
    {Δ q γ Dc Dz D Tc Tz T L U Wz a : ℝ}
    (hΔ : 0<Δ) (hγ : 0≤γ) (hDc : 0<Dc) (hDz : 0<Dz) (hD : 0<D)
    (hTc : 0≤Tc) (hL : 0≤L) (hU : 0≤U) (hWz : 0≤Wz) (ha : 0<a)
    (hproduct : Tc*Tz*D≤L*T*Dc*Dz)
    (hglobal : T≤U*D*Δ^(-2*q))
    (hzoom : Dz*Δ^(-q)*(Dz*Δ^q)^γ≤Wz*Tz)
    (hfloor : a≤Dz*Δ^q) :
    Tc≤Wz*L*U*a^(-γ)*Dc*Δ^(-q) := by
  let Y := Dz*Δ^q
  have hY : 0<Y := by dsimp [Y]; positivity
  have hf := Real.rpow_le_rpow ha.le hfloor hγ
  have hz : Dz*Δ^(-q)*a^γ≤Wz*Tz := (mul_le_mul_of_nonneg_left hf (by positivity)).trans hzoom
  have hh := mul_le_mul_of_nonneg_right hz (mul_nonneg hTc hD.le)
  have hp := (mul_le_mul_of_nonneg_left hproduct hWz).trans
    (show Wz*(L*T*Dc*Dz)≤Wz*(L*(U*D*Δ^(-2*q))*Dc*Dz) by gcongr)
  have ht : Tc*(Dz*D*Δ^(-q))*a^γ≤(Wz*L*U*Dc*Δ^(-q))*(Dz*D*Δ^(-q)) := by
    calc
      _ = Dz*Δ^(-q)*a^γ*(Tc*D) := by ring
      _ ≤ _ := hh
      _ = Wz*(Tc*Tz*D) := by ring
      _ ≤ _ := hp
      _ = _ := by rw [show -2*q=(-q)+(-q) by ring,Real.rpow_add hΔ]; ring
  have h1 : Tc*a^γ≤Wz*L*U*Dc*Δ^(-q) := by
    apply le_of_mul_le_mul_right _ (show 0<Dz*D*Δ^(-q) by positivity)
    exact (show (Tc*a^γ)*(Dz*D*Δ^(-q))=Tc*(Dz*D*Δ^(-q))*a^γ by ring).le.trans ht
  apply le_of_mul_le_mul_right _ (Real.rpow_pos_of_pos ha γ)
  calc
    _ ≤ _ := h1
    _ = _ := by rw [show (Wz*L*U*a^(-γ)*Dc*Δ^(-q))*a^γ=(Wz*L*U*Dc*Δ^(-q))*(a^(-γ)*a^γ) by ring,←Real.rpow_add ha,neg_add_cancel,Real.rpow_zero,mul_one]

/-- Conversely the improved weak estimate and the coarse degree
floor imply the correct lower order Δ^{-2q} for the coarse family. -/
theorem ren_dual_half_scale_tube_lower
    {Δ q γ Dc Tc Wc a : ℝ}
    (hΔ : 0<Δ) (hγ : 0≤γ) (hDc : 0<Dc) (hWc : 0≤Wc) (ha : 0<a)
    (hcoarse : Dc*Δ^(-q)*(Dc*Δ^q)^γ≤Wc*Tc)
    (hfloor : a≤Dc*Δ^q) :
    a^(1+γ)*Δ^(-2*q)≤Wc*Tc := by
  let X := Dc*Δ^q
  have hX : 0<X := by dsimp [X]; positivity
  have hpow : a^γ≤X^γ := Real.rpow_le_rpow ha.le hfloor hγ
  have h1 := mul_le_mul hfloor hpow (Real.rpow_nonneg ha.le _) hX.le
  have he : X*Δ^(-2*q)=Dc*Δ^(-q) := by
    dsimp only [X]
    rw [mul_assoc,←Real.rpow_add hΔ,show q + -2*q = -q by ring]
  calc
    _ = (a*a^γ)*Δ^(-2*q) := by rw [Real.rpow_add ha,Real.rpow_one]
    _ ≤ (X*X^γ)*Δ^(-2*q) := mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hΔ.le _)
    _ = _ := by rw [show X*X^γ*Δ^(-2*q)=(X*Δ^(-2*q))*X^γ by ring,he]
    _ ≤ _ := hcoarse

end
end Falconer
