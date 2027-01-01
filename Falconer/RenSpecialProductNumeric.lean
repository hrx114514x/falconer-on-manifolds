import Mathlib

namespace Falconer
noncomputable section

/-- Exact normalized special-product payments. Here r=Δ^q and
s=Δ^t. Fine/half-scale degree and tube cardinal saturation produce
the correct product tube count, local incident degree, longitudinal
cardinality/relative-energy loss, and original rich subset fraction.
No unproved incidence estimate is used in these scalar inequalities. -/
theorem ren_special_product_numeric
    {r s D Dc T Tc Tp Pc Q Y L₀ H₀ Kpc M₀ Lf U ad bd ac bc aT bt : ℝ}
    (hr : 0<r) (hs : 0<s) (hD : 0<D) (hDc : 0<Dc) (hT : 0≤T) (hTc : 0<Tc) (hTp : 0≤Tp)
    (hPc : 0<Pc) (hQ : 0<Q) (hY : 0≤Y)
    (hL₀ : 0<L₀) (hH₀ : 0<H₀) (hKpc : 0<Kpc) (hM₀ : 0≤M₀) (hLf : 0<Lf) (hU : 0≤U)
    (had : 0<ad) (hbd : 0<bd) (hac : 0<ac) (hbc : 0<bc) (hat : 0<aT) (hbt : 0<bt)
    (hDlo : ad≤D*r^2) (hDhi : D*r^2≤bd)
    (hDclo : ac≤Dc*r) (hDchi : Dc*r≤bc)
    (hTclo : aT≤Tc*r^2) (hTchi : Tc*r^2≤bt)
    (hglobal : T*r^2≤U*D)
    (hcap : Tp*Tc≤2*T)
    (hPclo : 1≤Kpc*Pc*s)
    (hQlo : Dc*Pc≤8*Tc*Q)
    (hYlo : Q≤2*L₀*Y) :
    let Λ := 128*(M₀*Dc*r)^2*Pc^2/Dc^2
    let a := D/(2*H₀*Dc*(Lf*D*r))
    Tp*r^2≤2*U*bd/aT ∧
      ad/(2*H₀*bc)≤(D/(2*H₀*Dc))*r ∧
      ac/(16*Kpc*bt*L₀)≤Y*(s/r) ∧
      4*Λ/Q^2≤32768*M₀^2*(bt/ac)^2 ∧
      1/(2*H₀*Lf*bc)≤a := by
  dsimp only
  refine ⟨?_,?_,?_,?_,?_⟩
  · have hTpay : T*r^4≤U*bd := by
      calc
        _ = (T*r^2)*r^2 := by ring
        _ ≤ (U*D)*r^2 := mul_le_mul_of_nonneg_right hglobal (sq_nonneg _)
        _ = U*(D*r^2) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hDhi hU
    apply (le_div_iff₀ hat).mpr
    calc
      _ ≤ (Tp*r^2)*(Tc*r^2) := mul_le_mul_of_nonneg_left hTclo (by positivity)
      _ = (Tp*Tc)*r^4 := by ring
      _ ≤ (2*T)*r^4 := mul_le_mul_of_nonneg_right hcap (by positivity)
      _ = 2*(T*r^4) := by ring
      _ ≤ _ := (mul_le_mul_of_nonneg_left hTpay (by norm_num : (0:ℝ)≤2)).trans_eq (by ring)
  · let z := (D/(2*H₀*Dc))*r
    have hz : 0≤z := by dsimp [z]; positivity
    change ad/(2*H₀*bc)≤z
    apply (div_le_iff₀ (by positivity : 0<2*H₀*bc)).mpr
    calc
      _ ≤ D*r^2 := hDlo
      _ = z*(2*H₀*(Dc*r)) := by dsimp [z]; field_simp; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hDchi (by positivity)) hz
  · have hratio : (Tc*r^2)*(Y*(s/r))=Tc*Y*r*s := by field_simp; ring
    apply (div_le_iff₀ (by positivity : 0<16*Kpc*bt*L₀)).mpr
    calc
      _ ≤ Kpc*(Dc*Pc)*r*s := by
        have hh := mul_le_mul hDclo hPclo (by positivity) (by positivity)
        exact (show ac=ac*1 by ring).le.trans (hh.trans_eq (by ring))
      _ ≤ Kpc*(8*Tc*Q)*r*s := by gcongr
      _ ≤ Kpc*(8*Tc*(2*L₀*Y))*r*s := by gcongr
      _ = (16*Kpc*L₀)*((Tc*r^2)*(Y*(s/r))) := by rw [hratio]; ring
      _ ≤ (16*Kpc*L₀)*(bt*(Y*(s/r))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hTchi (by positivity)) (by positivity)
      _ = _ := by ring
  · have hratio : Pc/Q≤8*Tc/Dc := by
      apply (div_le_iff₀ hQ).mpr
      have hh := (le_div_iff₀ hDc).mpr (show Pc*Dc≤8*Tc*Q by linarith [hQlo])
      exact hh.trans_eq (by ring)
    have hTc : Tc*r^2/(Dc*r)≤bt/ac := by
      apply (div_le_div_iff₀ (by positivity : 0<Dc*r) hac).mpr
      exact (mul_le_mul hTchi hDclo hac.le hbt.le)
    have hprod : r*(Pc/Q)≤8*(bt/ac) := by
      calc
        _ ≤ r*(8*Tc/Dc) := mul_le_mul_of_nonneg_left hratio hr.le
        _ = 8*(Tc*r^2/(Dc*r)) := by field_simp; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hTc (by norm_num)
    calc
      _ = 512*M₀^2*(r*(Pc/Q))^2 := by field_simp; ring
      _ ≤ 512*M₀^2*(8*(bt/ac))^2 := mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) hprod 2) (by positivity)
      _ = _ := by ring
  · have he : D/(2*H₀*Dc*(Lf*D*r))=1/(2*H₀*Lf*(Dc*r)) := by field_simp; ring
    rw [he]
    apply one_div_le_one_div_of_le (by positivity)
    exact mul_le_mul_of_nonneg_left hDchi (by positivity)

end
end Falconer
