import Falconer.RenGraphActualSpecialProductBounded
import Falconer.RenSpecialProductNumeric
import Falconer.RenLocalProductCosts
import Falconer.RenGraphDualHighDimension

namespace Falconer
noncomputable section
open Classical
variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)

set_option maxHeartbeats 1200000 in
/-- Actual product geometry with all normalized costs made
explicit. The input degree/tube saturations are themselves
theorems for actual selected graphs; this module transfers them to
the exact generated bounded special product, with no slicing
hypothesis. -/
theorem renGraph_special_product_normalized
    (b : OrthonormalBasis (Fin d) ℝ E) (n k : ℕ) (hk : k+1 ≤ d)
    (o : Fin d → ℝ) (P Pc : Finset (Fin d → ℤ)) (T Tc : Finset (RenGraphNetTube d))
    (F Fc : (Fin d → ℤ) → Finset (RenGraphNetTube d)) (D Dc : ℕ)
    (B C Bc Cc q t κ β Kpc Kpz Kt Ktc KtM H₀ U₀ af bd ac bc aT bT : ℝ)
    (hB : 0 ≤ B) (hC : 0 ≤ C) (hBc : 0 ≤ Bc) (hCc : 0 ≤ Cc)
    (hq : 0 ≤ q) (hqt : q ≤ t) (hβ : 0<β) (hβt : β ≤ t-(k:ℝ)) (hβκ : β ≤ κ)
    (hKpc : 1 ≤ Kpc) (hKpz : 1 ≤ Kpz) (hKt : 1 ≤ Kt) (hKtc : 1 ≤ Ktc) (hKtM : 1 ≤ KtM) (hH₀ : 0<H₀)
    (hU₀ : 0 ≤ U₀) (haf : 0<af) (hbd : 0<bd) (hac : 0<ac) (hbc : 0<bc) (haT : 0<aT) (hbT : 0<bT)
    (hgeom : renGraphNiceGeometry b (renDepthRadius (2*n)) B C o P T F D)
    (hgeomc : renGraphNiceGeometry b (renDepthRadius n) Bc Cc o Pc Tc Fc Dc)
    (hplate : renGraphPlateProfile b (renDepthRadius (2*n)) C P F D 1 Kt q)
    (hpc : renGraphPointProfile b (renDepthRadius n) o Pc Kpc t)
    (htc1 : renGraphPlateProfile b (renDepthRadius n) Cc Pc Fc Dc 1 Ktc q)
    (htcM : renGraphPlateProfile b (renDepthRadius n) Cc Pc Fc Dc (k+1) KtM κ)
    (hPc : Pc⊆P.image (RenGraphNetTube.coarsePoint o (renDepthRadius (2*n)) (renDepthRadius n)))
    (hlocal : ∀ Q∈Pc,∀ c r,renDepthRadius (2*n) ≤ r  → r ≤ renDepthRadius n  →
      (renGraphPointCubeCount b o (renDepthRadius (2*n)) (renOriginalCoarseFibre n o P Q) c r:ℝ) ≤
        Kpz*(renOriginalCoarseFibre n o P Q).card*(r/renDepthRadius n)^t)
    (hcap : ∀ U∈Tc,(renParentFibre T (RenGraphNetTube.coarseTag (renDepthRadius (2*n)) (renDepthRadius n)) U).card*Tc.card ≤ 2*T.card)
    (hmass : ∀ Q∈Pc,∀ U∈Fc Q,
      let P₀ := renOriginalCoarseFibre n o P Q
      let τ := RenGraphNetTube.coarseTag (d:=d) (renDepthRadius (2*n)) (renDepthRadius n)
      (D:ℝ)*P₀.card ≤ H₀*Dc*(renParentFibre (renParentEdges P₀ T F) (fun e=>τ e.2) U).card)
    (hDlo : af ≤ (D:ℝ)*(renDepthRadius n)^(2*q)) (hDhi : (D:ℝ)*(renDepthRadius n)^(2*q) ≤ bd)
    (hDclo : ac ≤ (Dc:ℝ)*(renDepthRadius n)^q) (hDchi : (Dc:ℝ)*(renDepthRadius n)^q ≤ bc)
    (hTclo : aT ≤ (Tc.card:ℝ)*(renDepthRadius n)^(2*q)) (hTchi : (Tc.card:ℝ)*(renDepthRadius n)^(2*q) ≤ bT)
    (hglobal : (T.card:ℝ)*(renDepthRadius n)^(2*q) ≤ U₀*D) :
    let Δ := renDepthRadius n
    let M₀ := Ktc*(renGraphPairPlateCost d Bc Cc)^q*((1+(n+1:ℕ)*2^t)*(Kpc*4^t))
    let L₀ : ℝ := ((2*⌈2*Cc⌉₊+1)^(d-1):ℕ)
    let R := max 1 (2*(d:ℝ))
    let A := renGraphAxisBandCost d Bc Cc
    let Cq := (1+(n+1:ℕ)*2^q)^2*(Kpz*4^t)*(Ktc*A^q)
    let Cp := (2*R+1)^k*2^t*(Kpz*4^t)
    let Cβ := (1+(n+1:ℕ)*2^β)^(k+2)*Cp^(k+1)*(KtM*A^κ)
    let H := max 1 (Real.sqrt ((R^2)^(k+1)*((Nat.factorial (k+1):ℝ)*((k+1:ℕ):ℝ)*(4/R))))
    let Lf := renOriginalFineParentDegreeCost d B C Kt q
    let a₀ := 1/(2*H₀*Lf*bc)
    let κ' := (β/2)/((k+2:ℕ):ℝ)
    let Kq := (16*Cq/a₀^2)*2^q
    let Kκ := max 1 (((4*Cβ*(2/a₀)^(k+2))*H^β)^(1/((k+2:ℕ):ℝ)))
    let J : ℝ := (Nat.log 2 P.card+1:ℕ)
    let A₀ := max 1 (d:ℝ)
    let Ky := 32768*M₀^2*(bT/ac)^2*L₀*(4*Cc+4)^(t-q)
    let Kx := 2*J*Kκ*((d:ℝ)+1)^κ'
    let ax := 1/(Kq*A₀^q*J)
    let aD := af/(2*H₀*bc)
    let bT' := 2*U₀*bd/aT
    let B' := max Bc ((d:ℝ)*(Bc+C+3))
    ∃ U : RenGraphNetTube d,∃ Y : Finset ℤ,∃ X : ℤ → Finset (Fin d → ℤ),
      ∃ T' : Finset (RenGraphNetTube d),∃ G : (Fin d → ℤ) → Finset (RenGraphNetTube d),
      let Z := Y.biUnion fun y=>(X y).image (U.productPoint y)
      Y.Nonempty ∧
      (∀ y∈Y,|o U.chart+Δ*(y:ℝ)| ≤ B') ∧
      (∀ c r,Δ ≤ r  → ((Y.filter fun y:ℤ=>|o U.chart+Δ*(y:ℝ)-c| ≤ r).card:ℝ) ≤ Ky*Y.card*r^(t-q)) ∧
      (∀ y∈Y,ax ≤ ((X y).card:ℝ)*Δ^q ∧
        (∀ w∈X y,w U.chart=0 ∧ ‖renSampleCellCorner b 0 Δ w‖ ≤ B') ∧
        (∀ c:E,∀ W:Submodule ℝ E,Module.finrank ℝ W=k  → ∀ r ≥ Δ,
          (((X y).filter fun w=>‖Wᗮ.orthogonalProjection (renSampleCellCorner b 0 Δ w-c)‖ ≤ r).card:ℝ) ≤
          Kx*(X y).card*r^κ')) ∧
      (T'.card:ℝ)*Δ^(2*q) ≤ bT' ∧
      (∀ t∈T',t.canonical ∧t.chart=U.chart ∧∀ i,|t.sl Δ i| ≤ 1) ∧
      (∀ p∈Z,G p⊆T' ∧ aD ≤ ((G p).card:ℝ)*Δ^q ∧
        ∀ t∈G p,t.hit Δ ((C+2)*Δ) (RenGraphNetTube.gridPoint (U.productOrigin o) Δ p)) := by
  dsimp only
  let δ := renDepthRadius (2*n)
  let Δ := renDepthRadius n
  let M₀ := Ktc*(renGraphPairPlateCost d Bc Cc)^q*((1+(n+1:ℕ)*2^t)*(Kpc*4^t))
  let M := M₀*Dc*Δ^q
  let Λ := 128*M^2*(Pc.card:ℝ)^2/(Dc:ℝ)^2
  let L₀ : ℝ := ((2*⌈2*Cc⌉₊+1)^(d-1):ℕ)
  let R := max 1 (2*(d:ℝ))
  let A := renGraphAxisBandCost d Bc Cc
  let Cq : ℝ := (1+(n+1:ℕ)*(2:ℝ)^q)^2*(Kpz*4^t)*(Ktc*A^q)
  let Cp : ℝ := (2*R+1)^k*(2:ℝ)^t*(Kpz*4^t)
  let Cβ : ℝ := (1+(n+1:ℕ)*(2:ℝ)^β)^(k+2)*Cp^(k+1)*(KtM*A^κ)
  let H := max 1 (Real.sqrt ((R^2)^(k+1)*((Nat.factorial (k+1):ℝ)*((k+1:ℕ):ℝ)*(4/R))))
  let Lf := renOriginalFineParentDegreeCost d B C Kt q
  let a₀ := 1/(2*H₀*Lf*bc)
  let a := (D:ℝ)/(2*H₀*Dc*(Lf*D*Δ^q))
  let κ' := (β/2)/((k+2:ℕ):ℝ)
  let Kq := (16*Cq/a₀^2)*2^q
  let Kκ := max 1 (((4*Cβ*(2/a₀)^(k+2))*H^β)^(1/((k+2:ℕ):ℝ)))
  let J : ℝ := (Nat.log 2 P.card+1:ℕ)
  let A₀ := max 1 (d:ℝ)
  let Ky := 32768*M₀^2*(bT/ac)^2*L₀*(4*Cc+4)^(t-q)
  let Kx := 2*J*Kκ*((d:ℝ)+1)^κ'
  let ax := 1/(Kq*A₀^q*J)
  let aD := af/(2*H₀*bc)
  let bT' := 2*U₀*bd/aT
  let B' := max Bc ((d:ℝ)*(Bc+C+3))
  have hΔ := renDepthRadius_pos n
  have hΔ1 : Δ ≤ 1 := by unfold Δ renDepthRadius; exact pow_le_one₀ (by norm_num) (by norm_num)
  have hD0 : 0<(D:ℝ) := by exact_mod_cast hgeom.2.1
  have hDc0 : 0<(Dc:ℝ) := by exact_mod_cast hgeomc.2.1
  have hPc0 : 0<(Pc.card:ℝ) := by exact_mod_cast hgeomc.1.card_pos
  have hA : 0<A := by dsimp [A,renGraphAxisBandCost]; positivity
  have hM₀ : 0 ≤ M₀ := by dsimp [M₀,renGraphPairPlateCost]; positivity
  have hLf : 0<Lf := by dsimp [Lf,renOriginalFineParentDegreeCost]; positivity
  have hL₀ : 0<L₀ := by dsimp [L₀]; positivity
  have ha₀ : 0<a₀ := by dsimp [a₀]; positivity
  have hCq : 0<Cq := by dsimp [Cq]; positivity
  have hCβ : 0 ≤ Cβ := by dsimp [Cβ,Cp]; positivity
  have hH : 0 ≤ H := by dsimp [H]; positivity
  have hKq : 0<Kq := by dsimp [Kq]; positivity
  have hJ : 0<J := by dsimp [J]; positivity
  have hA₀ : 0<A₀ := by dsimp [A₀]; positivity
  have hPcLower := renGraph_point_card_lower b o hΔ hΔ1 Pc hgeomc.1 Kpc t hpc
  obtain ⟨U,hU,Q₀,Y,X,G,hQ₀,hY,hQsize,hYsize,hYbound,hYprof,hX,hTcap,hTbounds,hG⟩ :=
    renGraph_actual_special_product_bounded b n k hk o P Pc T Tc F Fc D Dc B C Bc Cc q t κ β Kpc Kpz Kt Ktc KtM H₀
      hB hC hBc hCc hq hqt hβ hβt hβκ hKpc hKpz hKt hKtc hKtM hH₀
      hgeom hgeomc hplate hpc htc1 htcM hPc hlocal hcap hmass
  let T₀ := T.filter fun t=>t.coarseTag δ Δ=U
  let T' := T₀.image (RenGraphNetTube.anisotropicTag (2*n) n U)
  let r := Δ^q
  let s := Δ^t
  have hr : 0<r := Real.rpow_pos_of_pos hΔ _
  have hs : 0<s := Real.rpow_pos_of_pos hΔ _
  have hr2 : r^2=Δ^(2*q) := by dsimp [r]; rw [←Real.rpow_natCast (Δ^q),←Real.rpow_mul hΔ.le]; congr 1; ring
  have hTc0 : 0<(Tc.card:ℝ) := by exact_mod_cast Finset.card_pos.mpr ⟨U,hU⟩
  have hQ₀pos : 0<(Q₀.card:ℝ) := by exact_mod_cast hQ₀.card_pos
  have hh := ren_special_product_numeric (r:=r) (s:=s) (D:=D) (Dc:=Dc) (T:=T.card) (Tc:=Tc.card)
    (Tp:=T'.card) (Pc:=Pc.card) (Q:=Q₀.card) (Y:=Y.card) (L₀:=L₀) (H₀:=H₀) (Kpc:=Kpc)
    (M₀:=M₀) (Lf:=Lf) (U:=U₀) (ad:=af) (bd:=bd) (ac:=ac) (bc:=bc) (aT:=aT) (bt:=bT)
    hr hs hD0 hDc0 (Nat.cast_nonneg _) hTc0 (Nat.cast_nonneg _) hPc0 hQ₀pos (Nat.cast_nonneg _)
    hL₀ hH₀ (by linarith) hM₀ hLf hU₀ haf hbd hac hbc haT hbT
    (by rw [hr2]; exact hDlo) (by rw [hr2]; exact hDhi) hDclo hDchi
    (by rw [hr2]; exact hTclo) (by rw [hr2]; exact hTchi) (by rw [hr2]; exact hglobal)
    (by exact_mod_cast hTcap) hPcLower hQsize hYsize
  obtain ⟨hTp,hdeg,hYlo,hYcost,ha⟩ := hh
  have hlocalcost := ren_local_product_costs (a:=a) (a₀:=a₀) (Cq:=Cq) (Cβ:=Cβ) (H:=H) (q:=q) (β:=β) (k:=k)
    ha₀ ha hCq.le hCβ hH
  refine ⟨U,Y,X,T',G,hY,?_,?_,?_,?_,?_,?_⟩
  · intro y hy
    exact (hYbound y hy).trans (le_max_left _ _)
  · intro c r' hr'
    have hcost : (4*Λ/(Q₀.card:ℝ)^2)*L₀*(4*Cc+4)^(t-q) ≤ Ky :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hYcost (by positivity)) (by positivity)
    have he : 128*(Ktc*(renGraphPairPlateCost d Bc Cc)^q*Dc*Δ^q*((1+(n+1:ℕ)*2^t)*(Kpc*4^t)))^2*(Pc.card:ℝ)^2/(Dc:ℝ)^2=Λ := by
      dsimp [Λ,M,M₀]; ring
    have h := hYprof c r' hr'
    change _ ≤ (4*(128*(Ktc*(renGraphPairPlateCost d Bc Cc)^q*Dc*Δ^q*((1+(n+1:ℕ)*2^t)*(Kpc*4^t)))^2*(Pc.card:ℝ)^2/(Dc:ℝ)^2)/(Q₀.card:ℝ)^2)*L₀*(4*Cc+4)^(t-q)*Y.card*r'^(t-q) at h
    rw [he] at h
    exact h.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcost (Nat.cast_nonneg _)) (Real.rpow_nonneg (hΔ.le.trans hr') _))
  · intro y hy
    obtain ⟨hXn,hsize,hbound,hb,hp⟩ := hX y hy
    refine ⟨?_,fun z hz=>⟨(hbound z hz).1,(hbound z hz).2.trans (le_max_right _ _)⟩,?_⟩
    · exact ren_local_product_card_normalized hKq (Real.rpow_pos_of_pos hA₀ q) hr hJ (Nat.cast_nonneg _) hlocalcost.1 hsize
    · intro c W hW r' hr'
      exact (hp c W hW r' hr').trans (by
        change _ ≤ Kx*(X y).card*r'^κ'
        dsimp only [Kx]
        apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg (hΔ.le.trans hr') _)
        apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
        apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg (by positivity) _)
        exact mul_le_mul_of_nonneg_left hlocalcost.2 (by positivity))
  · rwa [hr2] at hTp
  · intro v hv
    obtain ⟨hcan,hchart,hsl⟩ := hTbounds v hv
    exact ⟨hcan,hchart,fun i=>(hsl i).1⟩
  · intro p hp
    obtain ⟨hsub,hdegree,hhit⟩ := hG p hp
    exact ⟨hsub,hdeg.trans (mul_le_mul_of_nonneg_right hdegree hr.le),hhit⟩

end
end Falconer
