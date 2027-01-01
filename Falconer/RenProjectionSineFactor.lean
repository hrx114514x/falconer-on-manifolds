import Falconer.RenDualIncidenceEnergy
import Falconer.RenKakeyaPairGeometry
import Falconer.RenActualGraphPlateTests

namespace Falconer
noncomputable section
open Classical Set Metric
open scoped InnerProductSpace
variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)

/-- Exact symmetry of the rank-one sine at unit axes. -/
theorem renPerpendicular_unit_sym_norm (u v : E) (hu : ‖u‖=1) (hv : ‖v‖=1) :
    ‖renPerpendicular u v‖=‖renPerpendicular v u‖ := by
  have h1 := renPerpendicular_unit_sq u v hu
  have h2 := renPerpendicular_unit_sq v u hv
  rw [hv] at h1
  rw [hu,real_inner_comm v u] at h2
  nlinarith [norm_nonneg (renPerpendicular u v),norm_nonneg (renPerpendicular v u)]

theorem renPerpendicular_line_projection (u z : E) (hu : ‖u‖=1) :
    ‖renPerpendicular u z‖=‖(ℝ ∙ u)ᗮ.orthogonalProjection z‖ := by
  rw [renGraph_plane_residual_eq]
  unfold renProjection renPerpendicular
  rw [ContinuousLinearMap.comp_apply]
  change ‖z-⟪z,u⟫_ℝ • u‖=‖z-((ℝ ∙ u).orthogonalProjection z:E)‖
  rw [Submodule.orthogonalProjection_singleton,hu]
  rw [real_inner_comm u z]
  simp

/-- For all nonzero point differences, projection energy factors
into radial magnitude and actual unit-axis sine. -/
theorem ren_projection_sine_factor (u z : E) (hu : ‖u‖=1) (hz : z≠0) :
    ‖renPerpendicular u z‖=‖z‖*‖(ℝ ∙ renUnit z)ᗮ.orthogonalProjection u‖ := by
  let v := renUnit z
  have hv : ‖v‖=1 := renUnit_norm hz
  have hnormz : ‖z‖≠0 := norm_ne_zero_iff.mpr hz
  have he : z=‖z‖ • v := by
    dsimp [v,renUnit]
    rw [smul_smul,mul_inv_cancel₀ hnormz,one_smul]
  calc
    _ = ‖renPerpendicular u (‖z‖ • v)‖ := by rw [←he]
    _ = ‖z‖*‖renPerpendicular u v‖ := by
      unfold renPerpendicular
      rw [real_inner_smul_left,show ‖z‖ • v-(‖z‖*⟪v,u⟫_ℝ) • u=‖z‖ • (v-⟪v,u⟫_ℝ • u) by rw [smul_sub,smul_smul],norm_smul,Real.norm_eq_abs,abs_norm]
    _ = ‖z‖*‖renPerpendicular v u‖ := by rw [renPerpendicular_unit_sym_norm u v hu hv]
    _ = _ := by rw [renPerpendicular_line_projection v u hv]

/-- Clipping independently at the actual resolution costs no loss:
the product of radial and angular clipped factors is bounded by
the clipped projected length. -/
theorem ren_clipped_projection_factor {δ a b : ℝ}
    (hδ : 0<δ) (hδ1 : δ≤1) (ha : 0≤a) (hb : 0≤b) (hb1 : b≤1) :
    max δ (min 1 a)*max δ b≤ max δ (a*b) := by
  have hA : max δ (min 1 a)≤1 := max_le hδ1 (min_le_left _ _)
  by_cases h : δ≤ min 1 a
  · rw [max_eq_right h]
    by_cases h' : δ≤b
    · rw [max_eq_right h']
      exact (mul_le_mul_of_nonneg_right (min_le_right _ _) hb).trans (le_max_right _ _)
    · rw [max_eq_left (le_of_not_ge h')]
      exact (show min 1 a*δ≤δ by nlinarith [min_le_left (1:ℝ) a]).trans (le_max_left _ _)
  · rw [max_eq_left (le_of_not_ge h)]
    exact (show δ*max δ b≤δ by nlinarith [max_le hδ1 hb1]).trans (le_max_left _ _)

end
end Falconer
