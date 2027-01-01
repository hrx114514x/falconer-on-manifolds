import Falconer.RenGraphZoomPointCounts
import Falconer.RenGraphNiceTransfers

namespace Falconer
noncomputable section
open Classical
variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)

/-- The full original fine-cell fiber, not the later trimmed incidence
configuration, gives its exact normalized local point profile. This
ensures a later rich subset of any original parent tube can invoke
the good-projection law, even when disjoint from other trimmings. -/
theorem renGraph_original_local_zoom_profile
    (b : OrthonormalBasis (Fin d) ℝ E) (N n : ℕ) (hn : n ≤ N)
    (o : Fin d → ℝ) (Q : Fin d → ℤ) (P : Finset (Fin d → ℤ))
    (K s : ℝ)
    (hparent : ∀ p∈P, RenGraphNetTube.coarsePoint o (renDepthRadius N) (renDepthRadius n) p=Q)
    (hpoint : ∀ c r,renDepthRadius N ≤ r  → r ≤ renDepthRadius n  →
      (renGraphPointCubeCount b o (renDepthRadius N) P c r:ℝ) ≤ K*P.card*(r/renDepthRadius n)^s) :
    let ψ := RenGraphNetTube.zoomPoint N n Q
    let Pz := P.image ψ
    (Pz.card=P.card) ∧
      (∀ z∈Pz,‖renSampleCellCorner b 0 (renDepthRadius (N-n)) z‖ ≤ (d:ℝ)) ∧
      renGraphPointProfile b (renDepthRadius (N-n)) 0 Pz K s := by
  dsimp only
  let δ := renDepthRadius N
  let Δ := renDepthRadius n
  let η := renDepthRadius (N-n)
  let a := RenGraphNetTube.gridPoint o Δ Q
  let ψ := RenGraphNetTube.zoomPoint N n Q
  let Pz := P.image ψ
  have hΔ := renDepthRadius_pos n
  have hη := renDepthRadius_pos (N-n)
  have he : Δ*η=δ := by rw [show η=δ/Δ from (RenGraphNetTube.renDepthRadius_ratio N n hn).symm]; field_simp
  have hcard : Pz.card=P.card := Finset.card_image_of_injective _ (RenGraphNetTube.zoomPoint_injective N n Q)
  refine ⟨hcard,?_,?_⟩
  · intro z hz
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hz
    change ‖renGraphLift b (RenGraphNetTube.gridPoint 0 η (ψ p))‖ ≤ (d:ℝ)
    refine (renGraphLift_coord_bound b _ (by norm_num) ?_).trans_eq (mul_one _)
    intro i
    have hh := renBushAddress_coordinate hΔ o (RenGraphNetTube.gridPoint o δ p) i
    change RenGraphNetTube.gridPoint o Δ (RenGraphNetTube.coarsePoint o δ Δ p) i ≤
      RenGraphNetTube.gridPoint o δ p i ∧ RenGraphNetTube.gridPoint o δ p i<
        RenGraphNetTube.gridPoint o Δ (RenGraphNetTube.coarsePoint o δ Δ p) i+Δ at hh
    rw [hparent p hp] at hh
    rw [RenGraphNetTube.zoomPoint_grid_identity N n hn o Q p i]
    change |(RenGraphNetTube.gridPoint o δ p i-a i)/Δ| ≤ 1
    rw [abs_div,abs_of_pos hΔ,div_le_iff₀ hΔ,one_mul,abs_of_nonneg (sub_nonneg.mpr hh.1)]
    linarith [hh.2]
  · intro c r hr hr1
    have hrδ : δ ≤ Δ*r := by rw [←he]; exact mul_le_mul_of_nonneg_left hr hΔ.le
    have hrΔ : Δ*r ≤ Δ := by simpa using mul_le_mul_of_nonneg_left hr1 hΔ.le
    have hh := hpoint (fun i=>a i+Δ*c i) (Δ*r) hrδ hrΔ
    rw [show Δ*r/Δ=r by field_simp] at hh
    rw [renGraph_zoom_cube_count b N n hn o Q P c r,hcard]
    exact hh

end
end Falconer
