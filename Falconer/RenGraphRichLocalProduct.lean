import Falconer.RenGraphGoodOriginalLocals
import Falconer.RenGraphOriginalParentDegree
import Falconer.RenOriginalParentRichPoints
import Falconer.RenOriginalRichProjectionTransfer
import Falconer.RenGraphProductTransverseLocal

namespace Falconer
noncomputable section
open Classical
variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)

def renOriginalFineParentDegreeCost (d : ℕ) (B C K q : ℝ) : ℝ :=
  K*(1+2*(d:ℝ)*(C+1)+4*d+4*((d:ℝ)*(3*B+C))*d)^q*(max 1 (2*(d:ℝ)*(C+B+6)))^q

/-- The actual original rich points in a selected coarse cell and
special good parent yield the genuine rounded transverse set with
true original fine incident tube witnesses. Constants are uniform
across selected coarse cells. -/
theorem renGraph_rich_local_product
    (b : OrthonormalBasis (Fin d) ℝ E) (n k : ℕ) (hk : k ≤ d)
    (o : Fin d → ℝ) (Q : Fin d → ℤ) (U : RenGraphNetTube d)
    (P : Finset (Fin d → ℤ)) (T : Finset (RenGraphNetTube d)) (F : (Fin d → ℤ) → Finset (RenGraphNetTube d)) (D Dc : ℕ)
    (B C K q β H₀ Cq Cβ H : ℝ)
    (hB : 0 ≤ B) (hC : 0 ≤ C) (hK : 1 ≤ K) (hq : 0 ≤ q) (hβ : 0<β)
    (hH₀ : 0<H₀) (hDc : 0<Dc) (hCq : 0<Cq) (hCβ : 0 ≤ Cβ) (hH : 0 ≤ H)
    (hgeom : renGraphNiceGeometry b (renDepthRadius (2*n)) B C o P T F D)
    (hplate : renGraphPlateProfile b (renDepthRadius (2*n)) C P F D 1 K q)
    (hP₀ : (renOriginalCoarseFibre n o P Q).Nonempty)
    (hmass : let P₀ := renOriginalCoarseFibre n o P Q
      let τ := RenGraphNetTube.coarseTag (d:=d) (renDepthRadius (2*n)) (renDepthRadius n)
      (D:ℝ)*P₀.card ≤ H₀*Dc*
        (renParentFibre (renParentEdges P₀ T F) (fun e=>τ e.2) U).card)
    (hgood : renOriginalLocalGoodAt b n k q β Cq Cβ H Q (renOriginalCoarseFibre n o P Q) U) :
    let δ := renDepthRadius (2*n)
    let Δ := renDepthRadius n
    let P₀ := renOriginalCoarseFibre n o P Q
    let L := renOriginalFineParentDegreeCost d B C K q*D*Δ^q
    let a := (D:ℝ)/(2*H₀*Dc*L)
    let κ := (β/2)/((k+2:ℕ):ℝ)
    let Kq := (16*Cq/a^2)*2^q
    let Kκ := max 1 (((4*Cβ*(2/a)^(k+2))*H^β)^(1/((k+2:ℕ):ℝ)))
    let J : ℝ := (Nat.log 2 P₀.card+1:ℕ)
    let A := max 1 (d:ℝ)
    let z := fun w=>renSampleCellCorner b 0 Δ w
    ∃ (Z : Finset (Fin d → ℤ)) (rep : (Fin d → ℤ) → Fin d → ℤ),
      Z.Nonempty ∧ 1 ≤ Kq*A^q*Δ^q*J*Z.card ∧
      (∀ w∈Z,w U.chart=0 ∧ rep w∈P₀ ∧
        D/(2*H₀*Dc) ≤ (((F (rep w)).filter fun t=>t.coarseTag δ Δ=U).card:ℝ) ∧
        ∀ i≠U.chart,|RenGraphNetTube.gridPoint 0 Δ w i-
          U.anisotropicPoint Δ (RenGraphNetTube.gridPoint o δ (rep w)) i| ≤ Δ) ∧
      (∀ c:E,∀ r ≥ Δ,((Z.filter fun w=>‖z w-c‖ ≤ r).card:ℝ) ≤
        2*J*Kq*((d:ℝ)+1)^q*Z.card*r^q) ∧
      (∀ c:E,∀ W:Submodule ℝ E,Module.finrank ℝ W=k  → ∀ r ≥ Δ,
        ((Z.filter fun w=>‖Wᗮ.orthogonalProjection (z w-c)‖ ≤ r).card:ℝ) ≤
        2*J*Kκ*((d:ℝ)+1)^κ*Z.card*r^κ) := by
  dsimp only
  let δ := renDepthRadius (2*n)
  let Δ := renDepthRadius n
  let P₀ := renOriginalCoarseFibre n o P Q
  let τ := RenGraphNetTube.coarseTag (d:=d) δ Δ
  let L := renOriginalFineParentDegreeCost d B C K q*D*Δ^q
  let a := (D:ℝ)/(2*H₀*Dc*L)
  let κ := (β/2)/((k+2:ℕ):ℝ)
  let Kq₀ := 16*Cq/a^2
  let Kκ₀ := (4*Cβ*(2/a)^(k+2))*H^β
  let Kq := Kq₀*2^q
  let Kκ := max 1 (Kκ₀^(1/((k+2:ℕ):ℝ)))
  let J : ℝ := (Nat.log 2 P₀.card+1:ℕ)
  have hδ := renDepthRadius_pos (2*n)
  have hΔ := renDepthRadius_pos n
  have hδΔ : δ ≤ Δ := by unfold δ Δ renDepthRadius; exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  have hΔ1 : Δ ≤ 1 := by unfold Δ renDepthRadius; exact pow_le_one₀ (by norm_num) (by norm_num)
  have hD0 : 0<(D:ℝ) := by exact_mod_cast hgeom.2.1
  have hDc0 : 0<(Dc:ℝ) := by exact_mod_cast hDc
  have hL : 0<L := by dsimp [L,renOriginalFineParentDegreeCost]; positivity
  have ha : 0<a := by dsimp [a]; positivity
  have hκ : 0 ≤ κ := by dsimp [κ]; positivity
  have hKq₀ : 0<Kq₀ := by dsimp [Kq₀]; positivity
  have hKκ₀ : 0 ≤ Kκ₀ := by dsimp [Kκ₀]; positivity
  have hKq : 0<Kq := by dsimp [Kq]; positivity
  have hKκ : 0 ≤ Kκ := (by norm_num : (0:ℝ) ≤ 1).trans (le_max_left _ _)
  have hPsub : P₀⊆P := Finset.filter_subset _ _
  have hUpper (p : Fin d → ℤ) (hp : p∈P₀) : (((F p).filter fun t=>τ t=U).card:ℝ) ≤ L :=
    renGraph_original_parent_degree_upper b hδ hδΔ hΔ1 hB hC o P T F D hgeom q K hq hK hplate p (hPsub hp) U
  obtain ⟨S,hSsub,hSsize,hSdegree⟩ := ren_original_parent_rich_points P₀ T F τ U
    (fun p hp=>(hgeom.2.2.2.2 p (hPsub hp)).1) D Dc H₀ L hD0 hDc0 hH₀ hL hmass hUpper
  have hSratio : a*P₀.card ≤ (S.card:ℝ) := by
    dsimp [a]
    rw [show (D:ℝ)/(2*H₀*Dc*L)*P₀.card=D*P₀.card/(2*H₀*Dc*L) by ring]
    exact (div_le_iff₀ (by positivity : 0<2*H₀*(Dc:ℝ)*L)).mpr (hSsize.trans_eq (by ring))
  have hS : S.Nonempty := Finset.card_pos.mp (by
    by_contra! h
    have hh := Nat.le_zero.mp h
    rw [hh,Nat.cast_zero] at hSratio
    exact (not_lt_of_ge hSratio) (mul_pos ha (by exact_mod_cast hP₀.card_pos)))
  have hgood' := hgood a ha
  obtain ⟨S',hS',hS'sub,hS'size,hball,hplane⟩ :=
    ren_original_rich_projection_transfer b n k Q P₀ S hSsub hS (U.physicalAxis b Δ) q β Kq₀ Kκ₀ a
      hq hβ.le hKq₀ hKκ₀ ha hSratio hgood'
  obtain ⟨Z,rep,hZ,hsize,hrep,hb,ht⟩ :=
    renGraph_product_transverse_local b n k hk o U Q S' hS' q κ Kq Kκ hq hκ hKq hKκ hball hplane
  let J' : ℝ := (Nat.log 2 S'.card+1:ℕ)
  have hJ : J' ≤ J := by
    dsimp [J',J]
    exact_mod_cast Nat.add_le_add_right (Nat.log_mono_right (Finset.card_le_card (hS'sub.trans hSsub))) 1
  have hJ0 : 0 ≤ J' := by dsimp [J']; positivity
  refine ⟨Z,rep,hZ,?_,?_,?_,?_⟩
  · exact hsize.trans (by gcongr)
  · intro w hw
    obtain ⟨h0,hp,htrans⟩ := hrep w hw
    exact ⟨h0,hSsub (hS'sub hp),hSdegree (rep w) (hS'sub hp),htrans⟩
  · intro c r hr
    exact (hb c r hr).trans (by gcongr; exact Real.rpow_nonneg (hΔ.le.trans hr) _)
  · intro c W hW r hr
    exact (ht c W hW r hr).trans (by gcongr; exact Real.rpow_nonneg (hΔ.le.trans hr) _)

end
end Falconer
