import Falconer.RenGraphShearTranslation
import Falconer.RenGraphShearPlatePullback
import Falconer.RenRoundedTransverseProfiles

namespace Falconer
noncomputable section
open Classical Set Metric
variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)

/-- For the original selected rich fine points of one selected
coarse cell, transfer the actual good orthogonal projection profiles
to anisotropic transverse coordinates, then select original
rounded cells with their witnesses. The resulting transverse
family lies in the exact chart-zero hyperplane. -/
theorem renGraph_product_transverse_local
    (b : OrthonormalBasis (Fin d) ℝ E) (n k : ℕ) (hk : k ≤ d)
    (o : Fin d → ℝ) (U : RenGraphNetTube d) (Q : Fin d → ℤ)
    (P : Finset (Fin d → ℤ)) (hP : P.Nonempty)
    (q κ Kq Kκ : ℝ) (hq : 0 ≤ q) (hκ : 0 ≤ κ) (hKq : 0<Kq) (hKκ : 0 ≤ Kκ)
    (hball : ∀ c:E,∀ r ≥ renDepthRadius n,
      ((P.filter fun p=>‖renPerpendicular (U.physicalAxis b (renDepthRadius n))
        (renSampleCellCorner b 0 (renDepthRadius n) (RenGraphNetTube.zoomPoint (2*n) n Q p))-c‖ ≤ r).card:ℝ) ≤
          Kq*P.card*r^q)
    (hplane : ∀ c:E,∀ W:Submodule ℝ E,Module.finrank ℝ W=k  → ∀ r ≥ renDepthRadius n,
      ((P.filter fun p=>‖Wᗮ.orthogonalProjection (renPerpendicular (U.physicalAxis b (renDepthRadius n))
        (renSampleCellCorner b 0 (renDepthRadius n) (RenGraphNetTube.zoomPoint (2*n) n Q p))-c)‖ ≤ r).card:ℝ) ≤
          Kκ*P.card*r^κ) :
    let δ := renDepthRadius (2*n)
    let Δ := renDepthRadius n
    let J : ℝ := (Nat.log 2 P.card+1:ℕ)
    let A := max 1 (d:ℝ)
    let z := fun a=>renSampleCellCorner b 0 Δ a
    ∃ (Z : Finset (Fin d → ℤ)) (rep : (Fin d → ℤ) → Fin d → ℤ),
      Z.Nonempty ∧ 1 ≤ Kq*A^q*Δ^q*J*Z.card ∧
      (∀ a∈Z,a U.chart=0 ∧ rep a∈P ∧
        ∀ i≠U.chart,|RenGraphNetTube.gridPoint 0 Δ a i-
          U.anisotropicPoint Δ (RenGraphNetTube.gridPoint o δ (rep a)) i| ≤ Δ) ∧
      (∀ c:E,∀ r ≥ Δ,((Z.filter fun a=>‖z a-c‖ ≤ r).card:ℝ) ≤
        2*J*Kq*((d:ℝ)+1)^q*Z.card*r^q) ∧
      (∀ c:E,∀ W:Submodule ℝ E,Module.finrank ℝ W=k  → ∀ r ≥ Δ,
        ((Z.filter fun a=>‖Wᗮ.orthogonalProjection (z a-c)‖ ≤ r).card:ℝ) ≤
        2*J*Kκ*((d:ℝ)+1)^κ*Z.card*r^κ) := by
  dsimp only
  let δ := renDepthRadius (2*n)
  let Δ := renDepthRadius n
  let x := fun p=>renSampleCellCorner b 0 Δ (RenGraphNetTube.zoomPoint (2*n) n Q p)
  let a := renSampleCellCorner b o Δ Q
  let c₀ := Δ⁻¹ • (renGraphShear b Δ U a-U.physicalAnchor b Δ)
  let w := fun p=>renGraphLift b (fun i=>if i=U.chart then 0 else
    U.anisotropicPoint Δ (RenGraphNetTube.gridPoint o δ p) i)
  let π := fun p=>renSampleCellAddress b 0 Δ (w p)
  have hΔ := renDepthRadius_pos n
  have hw (p : Fin d → ℤ) : w p=renGraphShear b Δ U (x p)+c₀ := by
    have hh := renGraph_anisotropic_zoom_translation b (2*n) n (by omega) o U Q p
    dsimp only at hh
    rw [show 2*n-n=n by omega] at hh
    exact hh
  have hball' (c : E) (r : ℝ) (hr : Δ ≤ r) :
      ((P.filter fun p=>‖w p-c‖ ≤ r).card:ℝ) ≤ Kq*P.card*r^q := by
    let V := fun p=>‖renPerpendicular (U.physicalAxis b Δ) (x p)-renPerpendicular (U.physicalAxis b Δ) (c-c₀)‖ ≤ r
    have hsub : P.filter (fun p=>‖w p-c‖ ≤ r)⊆P.filter V := by
      intro p hp
      obtain ⟨hpP,hp'⟩ := Finset.mem_filter.mp hp
      rw [hw,show renGraphShear b Δ U (x p)+c₀-c=renGraphShear b Δ U (x p)-(c-c₀) by abel] at hp'
      exact Finset.mem_filter.mpr ⟨hpP,renGraphShear_ball_pullback b Δ U (x p) (c-c₀) r hp'⟩
    exact (show ((P.filter fun p=>‖w p-c‖ ≤ r).card:ℝ) ≤ (P.filter V).card by exact_mod_cast Finset.card_le_card hsub).trans
      (hball _ r hr)
  have hplane' (c : E) (W : Submodule ℝ E) (hW : Module.finrank ℝ W=k) (r : ℝ) (hr : Δ ≤ r) :
      ((P.filter fun p=>‖Wᗮ.orthogonalProjection (w p-c)‖ ≤ r).card:ℝ) ≤ Kκ*P.card*r^κ := by
    obtain ⟨V,hV,hpull⟩ := renGraphShear_plate_pullback b Δ U W k hW hk (c-c₀)
    let H := fun p=>‖Vᗮ.orthogonalProjection (renPerpendicular (U.physicalAxis b Δ) (x p)-
        renPerpendicular (U.physicalAxis b Δ) (c-c₀))‖ ≤ r
    have hsub : P.filter (fun p=>‖Wᗮ.orthogonalProjection (w p-c)‖ ≤ r)⊆P.filter H := by
      intro p hp
      obtain ⟨hpP,hp'⟩ := Finset.mem_filter.mp hp
      rw [hw,show renGraphShear b Δ U (x p)+c₀-c=renGraphShear b Δ U (x p)-(c-c₀) by abel] at hp'
      exact Finset.mem_filter.mpr ⟨hpP,hpull (x p) r hp'⟩
    exact (show ((P.filter fun p=>‖Wᗮ.orthogonalProjection (w p-c)‖ ≤ r).card:ℝ) ≤ (P.filter H).card by exact_mod_cast Finset.card_le_card hsub).trans
      (hplane _ V hV r hr)
  obtain ⟨S,Z,hS,hsub,hZ,hsize,hrep,hb,ht⟩ :=
    ren_rounded_transverse_profiles b 0 Δ hΔ P hP w q κ Kq Kκ hq hκ hKq hKκ k hball' hplane'
  have hZ' : Z.Nonempty := by rw [hZ]; exact hS.image π
  let rep := fun a : Fin d → ℤ=>if ha : a∈Z then Classical.choose (hrep a ha) else 0
  refine ⟨Z,rep,hZ',hsize,?_,hb,ht⟩
  intro a ha
  have hh := Classical.choose_spec (hrep a ha)
  have ha' : π (rep a)=a := by simpa [rep,ha] using hh.2
  have haP : rep a∈P := hsub (by simpa [rep,ha] using hh.1)
  have hz : b.repr (w (rep a)) U.chart=0 := by dsimp [w]; rw [renGraphLift_coord]; simp
  refine ⟨?_,haP,?_⟩
  · rw [←ha']
    unfold π renSampleCellAddress renBushAddress
    simp [hz,hΔ.ne']
  · intro i hi
    have hc := renBushAddress_coordinate hΔ 0 (fun j=>b.repr (w (rep a)) j) i
    change RenGraphNetTube.gridPoint 0 Δ (π (rep a)) i ≤ b.repr (w (rep a)) i ∧
      b.repr (w (rep a)) i<RenGraphNetTube.gridPoint 0 Δ (π (rep a)) i+Δ at hc
    rw [ha'] at hc
    have he : b.repr (w (rep a)) i=U.anisotropicPoint Δ (RenGraphNetTube.gridPoint o δ (rep a)) i := by
      dsimp [w]
      rw [renGraphLift_coord]
      simp [hi]
    rw [he] at hc
    exact abs_le.mpr ⟨by linarith [hc.2],by linarith [hc.1]⟩

end
end Falconer
