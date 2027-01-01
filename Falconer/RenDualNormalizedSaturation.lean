import Falconer.RenDualHalfScaleSaturation
import Falconer.RenDualHalfScaleTubeSaturation

namespace Falconer
noncomputable section

/-- Fine normalized degree saturation from the improved actual weak
estimate and the failure upper ratio. -/
theorem ren_dual_fine_degree_saturation {δ q γ D T W U : ℝ}
    (hδ : 0<δ) (hγ : 0<γ) (hD : 0<D) (hW : 0≤W)
    (hweak : D*δ^(-q)*(D*δ^q)^γ≤W*T)
    (hfail : T≤U*D*δ^(-q)) :
    D*δ^q≤(W*U)^(1/γ) := by
  have hX : 0<D*δ^q := by positivity
  have hmain : (D*δ^q)^γ≤W*U := by
    apply le_of_mul_le_mul_left _ (show 0<D*δ^(-q) by positivity)
    exact hweak.trans ((mul_le_mul_of_nonneg_left hfail hW).trans_eq (by ring))
  have hh := Real.rpow_le_rpow (Real.rpow_nonneg hX.le _) hmain (one_div_nonneg.mpr hγ.le)
  rw [←Real.rpow_mul hX.le,show γ*(1/γ)=1 by field_simp,Real.rpow_one] at hh
  exact hh

/-- Half-scale normalized numbers: the same-edge product combined
with the improved weak estimates at both actual scales yields
coarse degree and coarse tube-family saturation. The local degree
floors are supplied by the true own-axis plates in applications. -/
theorem ren_dual_half_normalized
    {Δ q γ Dc Dz D Tc Tz T L U Wc Wz ac az : ℝ}
    (hΔ : 0<Δ) (hγ : 0<γ) (hDc : 0<Dc) (hDz : 0<Dz) (hD : 0<D)
    (hTc : 0≤Tc) (hTz : 0≤Tz) (hL : 0≤L) (hU : 0≤U)
    (hWc : 0<Wc) (hWz : 0≤Wz) (hac : 0<ac) (haz : 0<az)
    (hproduct : Tc*Tz*D≤L*T*Dc*Dz)
    (hglobal : T≤U*D*Δ^(-2*q))
    (hcoarse : Dc*Δ^(-q)*(Dc*Δ^q)^γ≤Wc*Tc)
    (hzoom : Dz*Δ^(-q)*(Dz*Δ^q)^γ≤Wz*Tz)
    (hfloorc : ac≤Dc*Δ^q) (hfloorz : az≤Dz*Δ^q) :
    let bD := (Wc*Wz*L*U*az^(-γ))^(1/γ)
    let bT := Wz*L*U*az^(-γ)*bD
    let aT := ac^(1+γ)/Wc
    Dc*Δ^q≤bD ∧ aT≤Tc*Δ^(2*q) ∧ Tc*Δ^(2*q)≤bT := by
  dsimp only
  let bD := (Wc*Wz*L*U*az^(-γ))^(1/γ)
  let bT := Wz*L*U*az^(-γ)*bD
  let aT := ac^(1+γ)/Wc
  have hDupper := ren_dual_half_scale_saturation hΔ hγ hDc hDz hD hTc hTz hL hU hWc.le hWz haz
    hproduct hglobal hcoarse hzoom hfloorz
  have hTupper := ren_dual_half_scale_tube_upper hΔ hγ.le hDc hDz hD hTc hL hU hWz haz
    hproduct hglobal hzoom hfloorz
  have hTlower := ren_dual_half_scale_tube_lower hΔ hγ.le hDc hWc.le hac hcoarse hfloorc
  refine ⟨hDupper,?_,?_⟩
  · dsimp [aT]
    apply (div_le_iff₀ hWc).mpr
    have hh := mul_le_mul_of_nonneg_right hTlower (Real.rpow_nonneg hΔ.le (2*q))
    rw [mul_assoc,←Real.rpow_add hΔ,show -2*q+2*q=0 by ring,Real.rpow_zero,mul_one] at hh
    exact hh.trans_eq (by ring)
  · have hh := mul_le_mul_of_nonneg_right hTupper (Real.rpow_nonneg hΔ.le (2*q))
    have he : (Wz*L*U*az^(-γ)*Dc*Δ^(-q))*Δ^(2*q)=Wz*L*U*az^(-γ)*(Dc*Δ^q) := by
      rw [mul_assoc,←Real.rpow_add hΔ,show -q+2*q=q by ring,mul_assoc]
    rw [he] at hh
    exact hh.trans (mul_le_mul_of_nonneg_left hDupper (by positivity))

end
end Falconer
