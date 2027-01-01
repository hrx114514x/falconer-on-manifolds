import Falconer.RenGraphHalfScaleSaturation
import Falconer.RenDualNormalizedSaturation

namespace Falconer
noncomputable section
open Classical
variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)

/-- Explicit weak constant for the actual finite canonical graph. -/
def renGraphDualWeakCost (d N : ℕ) (B C Kp Kt q t θ : ℝ) : ℝ :=
  (1+(N+1:ℕ)*2^t)*(Kp*4^t)*(Kt*(renGraphPairPlateCost d B C)^q)^θ*
    (renGraphPairPackingCost d C)^(1-θ)

def renGraphDegreeFloorCost (d : ℕ) (C K q : ℝ) : ℝ :=
  (K*(max 1 (2*(d:ℝ)*(C+1)))^q)⁻¹

/-- Actual fine and both half-scale canonical graphs meet weak
degree saturation with constants computed from their true geometric
profiles. All lower floors arise from actual own-axis plate tests. -/
theorem renGraph_actual_normalized_saturation
    (b : OrthonormalBasis (Fin d) ℝ E) (n : ℕ) (q t : ℝ)
    (hq : 0 ≤ q) (hqt : q<t) (ht : t ≤ (d-1:ℕ))
    (B C Bc Cc Bz Cz Kp Kpc Kpz Kt Ktc Ktz L U : ℝ)
    (hB : 0 ≤ B) (hC : 0 ≤ C) (hBc : 0 ≤ Bc) (hCc : 0 ≤ Cc) (hBz : 0 ≤ Bz) (hCz : 0 ≤ Cz)
    (hKp : 1 ≤ Kp) (hKpc : 1 ≤ Kpc) (hKpz : 1 ≤ Kpz) (hKt : 1 ≤ Kt) (hKtc : 1 ≤ Ktc) (hKtz : 1 ≤ Ktz)
    (hL : 0 ≤ L) (hU : 0 ≤ U)
    (o : Fin d → ℝ)
    (P Pc Pz : Finset (Fin d → ℤ)) (T Tc Tz : Finset (RenGraphNetTube d))
    (F Fc Fz : (Fin d → ℤ) → Finset (RenGraphNetTube d)) (D Dc Dz : ℕ)
    (hgf : renGraphNiceGeometry b (renDepthRadius (2*n)) B C o P T F D)
    (hgc : renGraphNiceGeometry b (renDepthRadius n) Bc Cc o Pc Tc Fc Dc)
    (hgz : renGraphNiceGeometry b (renDepthRadius n) Bz Cz 0 Pz Tz Fz Dz)
    (hpf : renGraphPointProfile b (renDepthRadius (2*n)) o P Kp t)
    (hpc : renGraphPointProfile b (renDepthRadius n) o Pc Kpc t)
    (hpz : renGraphPointProfile b (renDepthRadius n) 0 Pz Kpz t)
    (htf : renGraphPlateProfile b (renDepthRadius (2*n)) C P F D 1 Kt q)
    (htc : renGraphPlateProfile b (renDepthRadius n) Cc Pc Fc Dc 1 Ktc q)
    (htz : renGraphPlateProfile b (renDepthRadius n) Cz Pz Fz Dz 1 Ktz q)
    (hprod : (Tc.card:ℝ)*Tz.card*D ≤ L*T.card*Dc*Dz)
    (hglobal : (T.card:ℝ) ≤ U*D*(renDepthRadius n)^(-2*q))
    (hsmallf : (max 1 (2*(d:ℝ)*(C+1)))*renDepthRadius (2*n) ≤ 1)
    (hsmallc : (max 1 (2*(d:ℝ)*(Cc+1)))*renDepthRadius n ≤ 1)
    (hsmallz : (max 1 (2*(d:ℝ)*(Cz+1)))*renDepthRadius n ≤ 1) :
    let Δ := renDepthRadius n
    let θ := ((d-1:ℕ)-t)/((d-1:ℕ)-q)
    let γ := 1-θ
    let Wf := renGraphDualWeakCost d (2*n) B C Kp Kt q t θ
    let Wc := renGraphDualWeakCost d n Bc Cc Kpc Ktc q t θ
    let Wz := renGraphDualWeakCost d n Bz Cz Kpz Ktz q t θ
    let af := renGraphDegreeFloorCost d C Kt q
    let ac := renGraphDegreeFloorCost d Cc Ktc q
    let az := renGraphDegreeFloorCost d Cz Ktz q
    let bd := (Wf*U)^(1/γ)
    let bc := (Wc*Wz*L*U*az^(-γ))^(1/γ)
    let aT := ac^(1+γ)/Wc
    let bT := Wz*L*U*az^(-γ)*bc
    af ≤ (D:ℝ)*Δ^(2*q) ∧ (D:ℝ)*Δ^(2*q) ≤ bd ∧
      ac ≤ (Dc:ℝ)*Δ^q ∧ (Dc:ℝ)*Δ^q ≤ bc ∧ aT ≤ (Tc.card:ℝ)*Δ^(2*q) ∧ (Tc.card:ℝ)*Δ^(2*q) ≤ bT := by
  dsimp only
  let Δ := renDepthRadius n
  let δ := renDepthRadius (2*n)
  let θ := ((d-1:ℕ)-t)/((d-1:ℕ)-q)
  let γ := 1-θ
  let Wf := renGraphDualWeakCost d (2*n) B C Kp Kt q t θ
  let Wc := renGraphDualWeakCost d n Bc Cc Kpc Ktc q t θ
  let Wz := renGraphDualWeakCost d n Bz Cz Kpz Ktz q t θ
  let af := renGraphDegreeFloorCost d C Kt q
  let ac := renGraphDegreeFloorCost d Cc Ktc q
  let az := renGraphDegreeFloorCost d Cz Ktz q
  have hΔ := renDepthRadius_pos n
  have hδ := renDepthRadius_pos (2*n)
  have hδe : δ=Δ^2 := by unfold δ Δ renDepthRadius; rw [Nat.mul_comm,pow_mul]
  have hscale (s : ℝ) : δ^s=Δ^(2*s) := by rw [hδe,←Real.rpow_natCast Δ 2,←Real.rpow_mul hΔ.le]; norm_num; rfl
  have hqm : q<(d-1:ℕ) := hqt.trans_le ht
  have hγ : 0<γ := by
    dsimp only [γ,θ]
    have hh := (div_lt_one (sub_pos.mpr hqm)).mpr (show ((d-1:ℕ):ℝ)-t<((d-1:ℕ):ℝ)-q by linarith)
    linarith
  have hD : 0<(D:ℝ) := by exact_mod_cast hgf.2.1
  have hDc : 0<(Dc:ℝ) := by exact_mod_cast hgc.2.1
  have hDz : 0<(Dz:ℝ) := by exact_mod_cast hgz.2.1
  have hWf : 0<Wf := by dsimp [Wf,renGraphDualWeakCost,renGraphPairPlateCost,renGraphPairPackingCost]; positivity
  have hWc : 0<Wc := by dsimp [Wc,renGraphDualWeakCost,renGraphPairPlateCost,renGraphPairPackingCost]; positivity
  have hWz : 0<Wz := by dsimp [Wz,renGraphDualWeakCost,renGraphPairPlateCost,renGraphPairPackingCost]; positivity
  have haf : 0<af := by dsimp [af,renGraphDegreeFloorCost]; positivity
  have hac : 0<ac := by dsimp [ac,renGraphDegreeFloorCost]; positivity
  have haz : 0<az := by dsimp [az,renGraphDegreeFloorCost]; positivity
  have hf := renGraph_dual_weak_ratio b (2*n) B C Kp Kt q t hB hC hKp hKt hq hqt.le ht hqm o P T F D hgf hpf htf
  have hc := renGraph_dual_weak_ratio b n Bc Cc Kpc Ktc q t hBc hCc hKpc hKtc hq hqt.le ht hqm o Pc Tc Fc Dc hgc hpc htc
  have hz := renGraph_dual_weak_ratio b n Bz Cz Kpz Ktz q t hBz hCz hKpz hKtz hq hqt.le ht hqm 0 Pz Tz Fz Dz hgz hpz htz
  have hffloor := renGraph_degree_floor_normalized b hδ B C Kt q hC hKt hq o P T F D hgf htf hsmallf
  have hcfloor := renGraph_degree_floor_normalized b hΔ Bc Cc Ktc q hCc hKtc hq o Pc Tc Fc Dc hgc htc hsmallc
  have hzfloor := renGraph_degree_floor_normalized b hΔ Bz Cz Ktz q hCz hKtz hq 0 Pz Tz Fz Dz hgz htz hsmallz
  have hglobal' : (T.card:ℝ) ≤ U*D*δ^(-q) := hglobal.trans_eq (by rw [hscale]; congr 2; ring)
  have hDhi := ren_dual_fine_degree_saturation hδ hγ hD hWf.le hf hglobal'
  have hh := ren_dual_half_normalized hΔ hγ hDc hDz hD (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    hL hU hWc hWz.le hac haz hprod hglobal hc hz hcfloor hzfloor
  change af ≤ (D:ℝ)*δ^q at hffloor
  rw [hscale] at hffloor hDhi
  exact ⟨hffloor,hDhi,hcfloor,hh.1,hh.2.1,hh.2.2⟩

end
end Falconer
