import Falconer.RenGraphZoomGeometry
import Falconer.RenZoomSubtypeSubsetTransport
import Falconer.RenPoweredFrostman

namespace Falconer
noncomputable section
open Classical
variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)

/-- Transport an arbitrary original rich subset through the full
original local zoom, apply the good-projection law, and return its
selected subset of actual original fine labels with both usual
Frostman profiles. This removes the disjoint-trimming gap. -/
theorem ren_original_rich_projection_transfer
    (b : OrthonormalBasis (Fin d) ℝ E) (n k : ℕ)
    (Q : Fin d → ℤ) (P S : Finset (Fin d → ℤ)) (hS : S⊆P) (hSn : S.Nonempty)
    (u : E) (q β Kq Kκ a : ℝ) (hq : 0 ≤ q) (hβ : 0 ≤ β)
    (hKq : 0<Kq) (hKκ : 0 ≤ Kκ) (ha : 0<a)
    (hsize : a*P.card ≤ (S.card:ℝ))
    (hgood :
      let δ := renDepthRadius n
      let Z := P.image (RenGraphNetTube.zoomPoint (2*n) n Q)
      let x := fun z : ↥Z=>renSampleCellCorner b 0 δ (z:Fin d → ℤ)
      ∀ R : Finset ↥Z,R.Nonempty  →  a*P.card ≤ (R.card:ℝ)  →
        ∃ R' : Finset ↥Z,R'⊆R ∧ (R.card:ℝ) ≤ 2*R'.card ∧
          (∀ c:E,∀ r ≥ δ,((R'.filter fun p=>‖renPerpendicular u (x p)-c‖ ≤ r).card:ℝ) ≤ Kq*R'.card*(2*r)^q) ∧
          (∀ c:E,∀ W:Submodule ℝ E,Module.finrank ℝ W=k  → ∀ r,δ ≤ r  → r ≤ 1  →
            ((R'.filter fun p=>‖Wᗮ.orthogonalProjection (renPerpendicular u (x p)-c)‖ ≤ r).card:ℝ)^(k+2) ≤
              Kκ*(R'.card:ℝ)^(k+2)*r^(β/2))) :
    let δ := renDepthRadius n
    let x := fun p=>renSampleCellCorner b 0 δ (RenGraphNetTube.zoomPoint (2*n) n Q p)
    let κ := (β/2)/((k+2:ℕ):ℝ)
    let Kκ' := max 1 (Kκ^(1/((k+2:ℕ):ℝ)))
    ∃ S' : Finset (Fin d → ℤ),S'.Nonempty ∧ S'⊆S ∧ (S.card:ℝ) ≤ 2*S'.card ∧
      (∀ c:E,∀ r ≥ δ,((S'.filter fun p=>‖renPerpendicular u (x p)-c‖ ≤ r).card:ℝ) ≤ (Kq*2^q)*S'.card*r^q) ∧
      (∀ c:E,∀ W:Submodule ℝ E,Module.finrank ℝ W=k  → ∀ r ≥ δ,
        ((S'.filter fun p=>‖Wᗮ.orthogonalProjection (renPerpendicular u (x p)-c)‖ ≤ r).card:ℝ) ≤ Kκ'*S'.card*r^κ) := by
  dsimp only
  let δ := renDepthRadius n
  let f := RenGraphNetTube.zoomPoint (2*n) n Q
  let Z := P.image f
  let x := fun p=>renSampleCellCorner b 0 δ (f p)
  let κ := (β/2)/((k+2:ℕ):ℝ)
  let Kκ' := max 1 (Kκ^(1/((k+2:ℕ):ℝ)))
  have hδ := renDepthRadius_pos n
  obtain ⟨R,hR,hrep,htr⟩ := ren_zoom_subtype_subset_transport P S hS f (RenGraphNetTube.zoomPoint_injective _ _ _)
  have hRn : R.Nonempty := Finset.card_pos.mp (hR ▸ hSn.card_pos)
  have hRsize : a*P.card ≤ (R.card:ℝ) := by rw [hR]; exact hsize
  obtain ⟨R',hRsub,hR'size,hball,hplane⟩ := hgood R hRn hRsize
  obtain ⟨S',hSsub,hS'card,hcount⟩ := htr R' hRsub
  have hSsize : (S.card:ℝ) ≤ 2*S'.card := by rw [hS'card,←hR]; exact hR'size
  have hS'n : S'.Nonempty := Finset.card_pos.mp (by
    by_contra! h
    have hh := Nat.le_zero.mp h
    rw [hh,Nat.cast_zero,mul_zero] at hSsize
    exact (not_lt_of_ge hSsize) (by exact_mod_cast hSn.card_pos))
  have hκ : 0 ≤ κ := by dsimp [κ]; positivity
  have hKκ' : 1 ≤ Kκ' := le_max_left _ _
  refine ⟨S',hS'n,hSsub,hSsize,?_,?_⟩
  · intro c r hr
    let H := fun z : Fin d → ℤ=>‖renPerpendicular u (renSampleCellCorner b 0 δ z)-c‖ ≤ r
    change ((S'.filter fun p=>H (f p)).card:ℝ) ≤ _
    rw [hcount H,hS'card]
    exact (hball c r hr).trans_eq (by rw [Real.mul_rpow (by norm_num) (hδ.le.trans hr)]; ring)
  · intro c W hW r hr
    have hr0 := hδ.trans_le hr
    by_cases hr1 : r ≤ 1
    · let H := fun z : Fin d → ℤ=>‖Wᗮ.orthogonalProjection (renPerpendicular u (renSampleCellCorner b 0 δ z)-c)‖ ≤ r
      have hh := hplane c W hW r hr hr1
      have hbound := ren_powered_frostman (Nat.cast_nonneg _) (Nat.cast_nonneg _) hKκ hr0 (show 0<k+2 by omega) hh
      change ((S'.filter fun p=>H (f p)).card:ℝ) ≤ _
      rw [hcount H,hS'card]
      exact hbound.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (Nat.cast_nonneg _)) (Real.rpow_nonneg hr0.le _))
    · have hh : 1 ≤ Kκ'*r^κ := one_le_mul_of_one_le_of_one_le hKκ' (Real.one_le_rpow (le_of_not_ge hr1) hκ)
      exact (show ((S'.filter fun p=>‖Wᗮ.orthogonalProjection (renPerpendicular u (x p)-c)‖ ≤ r).card:ℝ) ≤ S'.card by exact_mod_cast Finset.card_filter_le _ _).trans
        (by
          have h1 := mul_le_mul_of_nonneg_right hh (Nat.cast_nonneg S'.card : 0 ≤ (S'.card:ℝ))
          nlinarith)

end
end Falconer
