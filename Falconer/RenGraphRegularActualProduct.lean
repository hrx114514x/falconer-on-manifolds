import Falconer.RenGraphRegularTwoScaleConfiguration
import Falconer.RenGraphActualNormalizedSaturation
import Falconer.RenGraphSpecialProductNormalized

namespace Falconer
noncomputable section
open Classical
variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)

structure RenRegularProductCosts where
  Ky : ℝ
  Kx : ℝ
  ax : ℝ
  aD : ℝ
  bT : ℝ
  B : ℝ
  C : ℝ
  κ : ℝ

/-- Fully explicit accumulated costs of the verified regular
geometric reduction. The three logarithmic factors are those of
the actual original/selected finite graph. -/
def renRegularProductCosts
    (d n k : ℕ) (B C q t κ β Kp Kr Kt KtM U Jp J₀ J₁ Jf : ℝ) : RenRegularProductCosts :=
  let Δ := renDepthRadius n
  let Bc := B+d*Δ
  let Cc := C+B+5
  let A₀ := 1+2*(d:ℝ)*(C+1)+4*d+4*((d:ℝ)*(3*B+C))*d
  let A₁ := 1+(d:ℝ)*(5+C)+(2*(d:ℝ)*(B+1)+(d:ℝ)*(3*B+C)+1)*(1+2*d)+d+2*d*(C+1)
  let Kpf := Jp*Kp
  let Kpc := 2*Jp*J₀^2*Kp*3^t
  let Kpz := 32*Jp*J₀^5*J₁*Kp*Kr
  let Ktc := 8*J₀*J₁*Kt*A₀^q
  let KtcM := 8*J₀*J₁*KtM*A₀^κ
  let Ktz := 64*J₀^3*J₁*Kt*A₁^q
  let L := 512*J₀^3*J₁
  let H₀ := 16*J₀^2*J₁
  let θ := ((d-1:ℕ)-t)/((d-1:ℕ)-q)
  let γ := 1-θ
  let Wf := renGraphDualWeakCost d (2*n) B C Kpf Kt q t θ
  let Wc := renGraphDualWeakCost d n Bc Cc Kpc Ktc q t θ
  let Wz := renGraphDualWeakCost d n d (C+2) Kpz Ktz q t θ
  let af := renGraphDegreeFloorCost d C Kt q
  let ac := renGraphDegreeFloorCost d Cc Ktc q
  let az := renGraphDegreeFloorCost d (C+2) Ktz q
  let bd := (Wf*U)^(1/γ)
  let bc := (Wc*Wz*L*U*az^(-γ))^(1/γ)
  let aT := ac^(1+γ)/Wc
  let bT := Wz*L*U*az^(-γ)*bc
  let M₀ := Ktc*(renGraphPairPlateCost d Bc Cc)^q*((1+(n+1:ℕ)*2^t)*(Kpc*4^t))
  let L₀ : ℝ := ((2*⌈2*Cc⌉₊+1)^(d-1):ℕ)
  let R := max 1 (2*(d:ℝ))
  let A := renGraphAxisBandCost d Bc Cc
  let Kl := 2*Jp*Kp*Kr
  let Cq := (1+(n+1:ℕ)*2^q)^2*(Kl*4^t)*(Ktc*A^q)
  let Cp := (2*R+1)^k*2^t*(Kl*4^t)
  let Cβ := (1+(n+1:ℕ)*2^β)^(k+2)*Cp^(k+1)*(KtcM*A^κ)
  let H := max 1 (Real.sqrt ((R^2)^(k+1)*((Nat.factorial (k+1):ℝ)*((k+1:ℕ):ℝ)*(4/R))))
  let Lf := renOriginalFineParentDegreeCost d B C Kt q
  let a₀ := 1/(2*H₀*Lf*bc)
  let κ' := (β/2)/((k+2:ℕ):ℝ)
  let Kq := (16*Cq/a₀^2)*2^q
  let Kκ := max 1 (((4*Cβ*(2/a₀)^(k+2))*H^β)^(1/((k+2:ℕ):ℝ)))
  ⟨32768*M₀^2*(bT/ac)^2*L₀*(4*Cc+4)^(t-q),
    2*Jf*Kκ*((d:ℝ)+1)^κ',
    1/(Kq*(max 1 (d:ℝ))^q*Jf),
    af/(2*H₀*bc),
    2*U*bd/aT,
    max Bc ((d:ℝ)*(Bc+C+3)),C+2,κ'⟩

/-- Actual normalized product output with explicit fixed numeric
costs, all independent of any slicing lower assumption. -/
def renRegularProductReady
    (b : OrthonormalBasis (Fin d) ℝ E) (n k : ℕ) (o : Fin d → ℝ)
    (q t : ℝ) (cost : RenRegularProductCosts) : Prop :=
  let Δ := renDepthRadius n
  ∃ U : RenGraphNetTube d,∃ Y : Finset ℤ,∃ X : ℤ → Finset (Fin d → ℤ),
    ∃ T' : Finset (RenGraphNetTube d),∃ G : (Fin d → ℤ) → Finset (RenGraphNetTube d),
    let Z := Y.biUnion fun y=>(X y).image (U.productPoint y)
    Y.Nonempty ∧
    (∀ y∈Y,|o U.chart+Δ*(y:ℝ)| ≤ cost.B) ∧
    (∀ c r,Δ ≤ r  → ((Y.filter fun y:ℤ=>|o U.chart+Δ*(y:ℝ)-c| ≤ r).card:ℝ) ≤ cost.Ky*Y.card*r^(t-q)) ∧
    (∀ y∈Y,cost.ax ≤ ((X y).card:ℝ)*Δ^q ∧
      (∀ w∈X y,w U.chart=0 ∧ ‖renSampleCellCorner b 0 Δ w‖ ≤ cost.B) ∧
      (∀ c:E,∀ W:Submodule ℝ E,Module.finrank ℝ W=k  → ∀ r ≥ Δ,
        (((X y).filter fun w=>‖Wᗮ.orthogonalProjection (renSampleCellCorner b 0 Δ w-c)‖ ≤ r).card:ℝ) ≤
        cost.Kx*(X y).card*r^cost.κ)) ∧
    (T'.card:ℝ)*Δ^(2*q) ≤ cost.bT ∧
    (∀ t∈T',t.canonical ∧t.chart=U.chart ∧∀ i,|t.sl Δ i| ≤ 1) ∧
    (∀ p∈Z,G p⊆T' ∧ cost.aD ≤ ((G p).card:ℝ)*Δ^q ∧
      ∀ t∈G p,t.hit Δ (cost.C*Δ) (RenGraphNetTube.gridPoint (U.productOrigin o) Δ p))

set_option maxHeartbeats 1600000 in
/-- Complete actual regular graph reduction to a bounded normalized
quasi-product, using the original regular profile, actual weak
incidence, actual two-scale rich selection, and same-witness special
product. The only failure premise is the original tube ratio. -/
theorem renGraph_regular_actual_product
    (b : OrthonormalBasis (Fin d) ℝ E) (n k : ℕ) (hk : k+1 ≤ d)
    (B C q t κ β Kp Kr Kt KtM U : ℝ)
    (hB : 0 ≤ B) (hC : 0 ≤ C) (hq : 0 ≤ q) (hqt : q<t) (ht : t ≤ (d-1:ℕ))
    (hβ : 0<β) (hβt : β ≤ t-(k:ℝ)) (hβκ : β ≤ κ)
    (hKp : 1 ≤ Kp) (hKr : 1 ≤ Kr) (hKt : 1 ≤ Kt) (hKtM : 1 ≤ KtM) (hU : 0 ≤ U)
    (o : Fin d → ℝ) (P : Finset (Fin d → ℤ)) (T : Finset (RenGraphNetTube d))
    (F : (Fin d → ℤ) → Finset (RenGraphNetTube d)) (D : ℕ)
    (hgeom : renGraphNiceGeometry b (renDepthRadius (2*n)) B C o P T F D)
    (hpoint : renGraphPointProfile b (renDepthRadius (2*n)) o P Kp t)
    (hregular : ((P.image (RenGraphNetTube.coarsePoint o (renDepthRadius (2*n)) (renDepthRadius n))).card:ℝ) ≤ Kr*(renDepthRadius n)^(-t))
    (hplate : renGraphPlateProfile b (renDepthRadius (2*n)) C P F D 1 Kt q)
    (hplateM : renGraphPlateProfile b (renDepthRadius (2*n)) C P F D (k+1) KtM κ)
    (hfail : (T.card:ℝ) ≤ U*D*(renDepthRadius n)^(-2*q))
    (hsmallf : (max 1 (2*(d:ℝ)*(C+1)))*renDepthRadius (2*n) ≤ 1)
    (hsmallc : (max 1 (2*(d:ℝ)*(C+B+6)))*renDepthRadius n ≤ 1)
    (hsmallz : (max 1 (2*(d:ℝ)*(C+3)))*renDepthRadius n ≤ 1) :
    let Jp : ℝ := (Nat.log 2 P.card+1:ℕ)
    let J₀ : ℝ := (Nat.log 2 T.card+1:ℕ)
    ∃ P' : Finset (Fin d → ℤ),P'.Nonempty ∧ P'⊆P ∧ (P.card:ℝ) ≤ Jp*P'.card ∧
      let J₁ : ℝ := (Nat.log 2 (P'.card*T.card)+1:ℕ)
      let Jf : ℝ := (Nat.log 2 P'.card+1:ℕ)
      renRegularProductReady b n k o q t (renRegularProductCosts d n k B C q t κ β Kp Kr Kt KtM U Jp J₀ J₁ Jf) := by
  dsimp only
  let δ := renDepthRadius (2*n)
  let Δ := renDepthRadius n
  let π := RenGraphNetTube.coarsePoint o δ Δ
  let Jp : ℝ := (Nat.log 2 P.card+1:ℕ)
  let J₀ : ℝ := (Nat.log 2 T.card+1:ℕ)
  let Bc := B+d*Δ
  let Cc := C+B+5
  let A₀ := 1+2*(d:ℝ)*(C+1)+4*d+4*((d:ℝ)*(3*B+C))*d
  let A₁ := 1+(d:ℝ)*(5+C)+(2*(d:ℝ)*(B+1)+(d:ℝ)*(3*B+C)+1)*(1+2*d)+d+2*d*(C+1)
  let θ := ((d-1:ℕ)-t)/((d-1:ℕ)-q)
  let γ := 1-θ
  have hΔ := renDepthRadius_pos n
  have ht0 := hq.trans hqt.le
  have hκ := hβ.le.trans hβκ
  have hD0 : 0<(D:ℝ) := by exact_mod_cast hgeom.2.1
  obtain ⟨P',Pc,Tc,Fc,Dc,Pz,Tz,Fz,Dz,hPsub,hPsize,hgf,hpf,htf,htfM,hgc,hPc,hpc,htc,htcM,hlocal,hz,hcap,hmass⟩ :=
    renGraph_regular_two_scale_configuration b n k B C q t κ Kp Kr Kt KtM hB hC hq ht0 hκ hKp hKr hKt hKtM
      o P T F D hgeom hpoint hregular hplate hplateM
  let J₁ : ℝ := (Nat.log 2 (P'.card*T.card)+1:ℕ)
  let Jf : ℝ := (Nat.log 2 P'.card+1:ℕ)
  let Kpf := Jp*Kp
  let Kpc := 2*Jp*J₀^2*Kp*3^t
  let Kpz := 32*Jp*J₀^5*J₁*Kp*Kr
  let Ktc := 8*J₀*J₁*Kt*A₀^q
  let KtcM := 8*J₀*J₁*KtM*A₀^κ
  let Ktz := 64*J₀^3*J₁*Kt*A₁^q
  let L := 512*J₀^3*J₁
  let H₀ := 16*J₀^2*J₁
  let Kl := 2*Jp*Kp*Kr
  let Wf := renGraphDualWeakCost d (2*n) B C Kpf Kt q t θ
  let Wc := renGraphDualWeakCost d n Bc Cc Kpc Ktc q t θ
  let Wz := renGraphDualWeakCost d n d (C+2) Kpz Ktz q t θ
  let af := renGraphDegreeFloorCost d C Kt q
  let ac := renGraphDegreeFloorCost d Cc Ktc q
  let az := renGraphDegreeFloorCost d (C+2) Ktz q
  let bd := (Wf*U)^(1/γ)
  let bc := (Wc*Wz*L*U*az^(-γ))^(1/γ)
  let aT := ac^(1+γ)/Wc
  let bT := Wz*L*U*az^(-γ)*bc
  have hJp : 1 ≤ Jp := by dsimp [Jp]; push_cast; linarith [show 0 ≤ (Nat.log 2 P.card:ℝ) by positivity]
  have hJ₀ : 1 ≤ J₀ := by dsimp [J₀]; push_cast; linarith [show 0 ≤ (Nat.log 2 T.card:ℝ) by positivity]
  have hJ₁ : 1 ≤ J₁ := by dsimp [J₁]; push_cast; linarith [show 0 ≤ (Nat.log 2 (P'.card*T.card):ℝ) by positivity]
  have hA₀ : 1 ≤ A₀ := by dsimp [A₀]; nlinarith [show 0 ≤ 2*(d:ℝ)*(C+1) by positivity,show 0 ≤ 4*((d:ℝ)*(3*B+C))*d by positivity]
  have hA₁ : 1 ≤ A₁ := by dsimp [A₁]; nlinarith [show 0 ≤ (d:ℝ)*(5+C) by positivity,show 0 ≤ (2*(d:ℝ)*(B+1)+(d:ℝ)*(3*B+C)+1)*(1+2*d) by positivity,show 0 ≤ 2*(d:ℝ)*(C+1) by positivity]
  have hKpf : 1 ≤ Kpf := one_le_mul_of_one_le_of_one_le hJp hKp
  have hKpc : 1 ≤ Kpc := one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (by norm_num) hJp) (one_le_pow₀ hJ₀)) hKp) (Real.one_le_rpow (by norm_num) ht0)
  have hKpz : 1 ≤ Kpz := one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (by norm_num) hJp) (one_le_pow₀ hJ₀)) hJ₁) hKp) hKr
  have hKtc : 1 ≤ Ktc := one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (by norm_num) hJ₀) hJ₁) hKt) (Real.one_le_rpow hA₀ hq)
  have hKtcM : 1 ≤ KtcM := one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (by norm_num) hJ₀) hJ₁) hKtM) (Real.one_le_rpow hA₀ hκ)
  have hKtz : 1 ≤ Ktz := one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ hJ₀)) hJ₁) hKt) (Real.one_le_rpow hA₁ hq)
  have hKl : 1 ≤ Kl := one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
    (by norm_num) hJp) hKp) hKr
  have hL : 0 ≤ L := by dsimp [L]; positivity
  have hH₀ : 0<H₀ := by dsimp [H₀]; positivity
  have hBc : 0 ≤ Bc := by dsimp [Bc]; positivity
  have hCc : 0 ≤ Cc := by dsimp [Cc]; positivity
  obtain ⟨Q,hQ⟩ := hgc.1
  obtain ⟨hgz,hpz,htz,hprod⟩ := hz Q hQ
  have hsat := renGraph_actual_normalized_saturation b n q t hq hqt ht B C Bc Cc d (C+2) Kpf Kpc Kpz Kt Ktc Ktz L U
    hB hC hBc hCc (Nat.cast_nonneg d) (by linarith) hKpf hKpc hKpz hKt hKtc hKtz hL hU o P' Pc (Pz Q) T Tc (Tz Q)
    F Fc (Fz Q) D Dc (Dz Q) hgf hgc hgz hpf hpc hpz htf htc htz hprod hfail hsmallf
    (by simpa [Cc,show C+B+5+1=C+B+6 by ring] using hsmallc)
    (by simpa [show C+2+1=C+3 by ring] using hsmallz)
  obtain ⟨hDlo,hDhi,hDclo,hDchi,hTclo,hTchi⟩ := hsat
  have haf : 0<af := by dsimp [af,renGraphDegreeFloorCost]; positivity
  have hac : 0<ac := by dsimp [ac,renGraphDegreeFloorCost]; positivity
  have hbd : 0<bd := haf.trans_le (hDlo.trans hDhi)
  have hbc : 0<bc := hac.trans_le (hDclo.trans hDchi)
  have haT : 0<aT := by dsimp [aT,ac,Wc,renGraphDegreeFloorCost,renGraphDualWeakCost,renGraphPairPlateCost,renGraphPairPackingCost]; positivity
  have hbT : 0<bT := haT.trans_le (hTclo.trans hTchi)
  have hglob : (T.card:ℝ)*Δ^(2*q) ≤ U*D := by
    have hh := mul_le_mul_of_nonneg_right hfail (Real.rpow_nonneg hΔ.le (2*q))
    rw [mul_assoc,←Real.rpow_add hΔ,show -2*q+2*q=0 by ring,Real.rpow_zero,mul_one] at hh
    exact hh
  have hh := renGraph_special_product_normalized b n k hk o P' Pc T Tc F Fc D Dc B C Bc Cc q t κ β Kpc Kl Kt Ktc KtcM H₀ U
    af bd ac bc aT bT hB hC hBc hCc hq hqt.le hβ hβt hβκ hKpc hKl hKt hKtc hKtcM hH₀ hU haf hbd hac hbc haT hbT
    hgf hgc htf hpc htc htcM hPc hlocal hcap hmass hDlo hDhi hDclo hDchi hTclo hTchi hglob
  refine ⟨P',hgf.1,hPsub,hPsize,?_⟩
  exact hh

end
end Falconer
