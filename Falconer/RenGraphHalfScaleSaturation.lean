import Falconer.RenGraphDualWeakRatio
import Falconer.RenDualHalfScaleSaturation
import Falconer.RenGraphDualHighDimension

namespace Falconer
noncomputable section
open Classical
variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)

/-- Actual graph weak estimate and the existence of an actual tube
in its own rank-one physical plate give the normalized degree floor. -/
theorem renGraph_degree_floor_normalized
    (b : OrthonormalBasis (Fin d) ℝ E) {δ : ℝ} (hδ : 0<δ)
    (B C K q : ℝ) (hC : 0≤C) (hK : 1≤K) (hq : 0≤q)
    (o : Fin d → ℝ) (P : Finset (Fin d → ℤ)) (T : Finset (RenGraphNetTube d))
    (F : (Fin d → ℤ) → Finset (RenGraphNetTube d)) (D : ℕ)
    (hgeom : renGraphNiceGeometry b δ B C o P T F D)
    (hplate : renGraphPlateProfile b δ C P F D 1 K q)
    (hsmall : (max 1 (2*(d:ℝ)*(C+1)))*δ≤1) :
    (K*(max 1 (2*(d:ℝ)*(C+1)))^q)⁻¹≤(D:ℝ)*δ^q := by
  let A := max 1 (2*(d:ℝ)*(C+1))
  have hA : 1≤A := le_max_left _ _
  have hA0 : 0<A := by linarith
  obtain ⟨p,hp⟩ := hgeom.1
  have hFcard := (hgeom.2.2.2.2 p hp).2.1
  have hF : (F p).Nonempty := Finset.card_pos.mp (hFcard ▸ hgeom.2.1)
  have hh := renGraph_degree_lower b δ ((2*(d:ℝ)*(C+1))*δ) (A*δ) K q
    (by simpa using mul_le_mul_of_nonneg_right hA hδ.le) hsmall
    (mul_le_mul_of_nonneg_right (le_max_right _ _) hδ.le) (F p) hF (by
      intro c W hW r hr h1
      rw [hFcard]
      exact hplate p hp c W hW r hr h1)
  rw [hFcard,Real.mul_rpow hA0.le hδ.le] at hh
  rw [←one_div]
  apply (div_le_iff₀ (show 0<K*A^q by positivity)).2
  exact hh.trans_eq (by ring)

/-- The actual geometric coarse and local configurations, with their
original same-edge ratio, satisfy the half-scale saturation estimate.
This is not a claim of the remaining hard dual induction. -/
theorem renGraph_half_scale_saturation
    (b : OrthonormalBasis (Fin d) ℝ E) (n : ℕ) (q t : ℝ)
    (hq : 0≤q) (hqt : q<t) (ht : t≤(d-1:ℕ))
    (Bc Cc Bz Cz Kpc Kpz Ktc Ktz L U : ℝ)
    (hBc : 0≤Bc) (hCc : 0≤Cc) (hBz : 0≤Bz) (hCz : 0≤Cz)
    (hKpc : 1≤Kpc) (hKpz : 1≤Kpz) (hKtc : 1≤Ktc) (hKtz : 1≤Ktz)
    (hL : 0≤L) (hU : 0≤U)
    (o : Fin d → ℝ)
    (Pc Pz : Finset (Fin d → ℤ)) (Tc Tz : Finset (RenGraphNetTube d))
    (Fc Fz : (Fin d → ℤ) → Finset (RenGraphNetTube d))
    (Dc Dz D T : ℕ) (hD : 0<D)
    (hgc : renGraphNiceGeometry b (renDepthRadius n) Bc Cc o Pc Tc Fc Dc)
    (hgz : renGraphNiceGeometry b (renDepthRadius n) Bz Cz 0 Pz Tz Fz Dz)
    (hpc : renGraphPointProfile b (renDepthRadius n) o Pc Kpc t)
    (hpz : renGraphPointProfile b (renDepthRadius n) 0 Pz Kpz t)
    (htc : renGraphPlateProfile b (renDepthRadius n) Cc Pc Fc Dc 1 Ktc q)
    (htz : renGraphPlateProfile b (renDepthRadius n) Cz Pz Fz Dz 1 Ktz q)
    (hprod : (Tc.card:ℝ)*Tz.card*D≤L*T*Dc*Dz)
    (hglobal : (T:ℝ)≤U*D*(renDepthRadius n)^(-2*q))
    (hsmall : (max 1 (2*(d:ℝ)*(Cz+1)))*renDepthRadius n≤1) :
    let Δ := renDepthRadius n
    let θ := ((d-1:ℕ)-t)/((d-1:ℕ)-q)
    let γ := 1-θ
    let Wc := (1+(n+1:ℕ)*2^t)*(Kpc*4^t)*(Ktc*(renGraphPairPlateCost d Bc Cc)^q)^θ*(renGraphPairPackingCost d Cc)^γ
    let Wz := (1+(n+1:ℕ)*2^t)*(Kpz*4^t)*(Ktz*(renGraphPairPlateCost d Bz Cz)^q)^θ*(renGraphPairPackingCost d Cz)^γ
    let a := (Ktz*(max 1 (2*(d:ℝ)*(Cz+1)))^q)⁻¹
    (Dc:ℝ)*Δ^q≤(Wc*Wz*L*U*a^(-γ))^(1/γ) := by
  dsimp only
  let Δ := renDepthRadius n
  let θ := ((d-1:ℕ)-t)/((d-1:ℕ)-q)
  let γ := 1-θ
  let Wc := (1+(n+1:ℕ)*2^t)*(Kpc*4^t)*(Ktc*(renGraphPairPlateCost d Bc Cc)^q)^θ*(renGraphPairPackingCost d Cc)^γ
  let Wz := (1+(n+1:ℕ)*2^t)*(Kpz*4^t)*(Ktz*(renGraphPairPlateCost d Bz Cz)^q)^θ*(renGraphPairPackingCost d Cz)^γ
  let a := (Ktz*(max 1 (2*(d:ℝ)*(Cz+1)))^q)⁻¹
  have hqm : q<(d-1:ℕ) := hqt.trans_le ht
  have hγ : 0<γ := by
    dsimp only [γ,θ]
    have hh := (div_lt_one (sub_pos.mpr hqm)).mpr (show ((d-1:ℕ):ℝ)-t<((d-1:ℕ):ℝ)-q by linarith)
    linarith
  have hΔ := renDepthRadius_pos n
  have hDc : 0<(Dc:ℝ) := by exact_mod_cast hgc.2.1
  have hDz : 0<(Dz:ℝ) := by exact_mod_cast hgz.2.1
  have hD' : 0<(D:ℝ) := by exact_mod_cast hD
  have hWc : 0≤Wc := by dsimp [Wc,renGraphPairPlateCost,renGraphPairPackingCost]; positivity
  have hWz : 0≤Wz := by dsimp [Wz,renGraphPairPlateCost,renGraphPairPackingCost]; positivity
  have ha : 0<a := by dsimp [a]; positivity
  have hc := renGraph_dual_weak_ratio b n Bc Cc Kpc Ktc q t hBc hCc hKpc hKtc hq hqt.le ht hqm o Pc Tc Fc Dc hgc hpc htc
  have hz := renGraph_dual_weak_ratio b n Bz Cz Kpz Ktz q t hBz hCz hKpz hKtz hq hqt.le ht hqm 0 Pz Tz Fz Dz hgz hpz htz
  have hf := renGraph_degree_floor_normalized b hΔ Bz Cz Ktz q hCz hKtz hq 0 Pz Tz Fz Dz hgz htz hsmall
  exact ren_dual_half_scale_saturation hΔ hγ hDc hDz hD' (Nat.cast_nonneg _) (Nat.cast_nonneg _) hL hU hWc hWz ha hprod hglobal hc hz hf

end
end Falconer
