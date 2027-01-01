import Falconer.RenGraphShearComparison
import Falconer.RenContractionPlaneBand

namespace Falconer
noncomputable section
open Classical Set Metric Submodule
open scoped InnerProductSpace
variable {d : ℕ} {X : Type*} [DecidableEq X]
local notation "E" => EuclideanSpace ℝ (Fin d)

theorem renOrthProj_perpendicular_eq (v x : E) (hv : ‖v‖=1) :
    (((ℝ ∙ v)ᗮ).orthogonalProjection x:E)=renPerpendicular v x := by
  rw [(ℝ ∙ v).orthogonalProjection_orthogonal_val,Submodule.orthogonalProjection_singleton,hv]
  unfold renPerpendicular
  rw [real_inner_comm v x]
  norm_num

set_option maxHeartbeats 400000 in
/-- A shear-normal candidate plate pulls back to an actual affine
same-rank plate under the orthogonal projection of the original
points, using its contraction and extending the image rank if
necessary. This transports all good-projection bounds to genuine
chart anisotropic transverse coordinates. -/
theorem renGraphShear_plate_pullback
    (b : OrthonormalBasis (Fin d) ℝ E) (Δ : ℝ) (U : RenGraphNetTube d)
    (A : Submodule ℝ E) (k : ℕ) (hA : Module.finrank ℝ A=k) (hk : k≤d)
    (c : E) :
    ∃ W : Submodule ℝ E,Module.finrank ℝ W=k ∧
      ∀ x : E,∀ r : ℝ,
        ‖Aᗮ.orthogonalProjection (renGraphShear b Δ U x-c)‖≤r →
        ‖Wᗮ.orthogonalProjection (renPerpendicular (U.physicalAxis b Δ) x-
          renPerpendicular (U.physicalAxis b Δ) c)‖≤r := by
  let v := U.physicalAxis b Δ
  let L : E→L[ℝ] E := renProjection (ℝ ∙ v)ᗮ
  have hv : ‖v‖=1 := U.physicalAxis_unit b Δ
  obtain ⟨W,hW,hband⟩ := ren_contraction_plane_band L (renProjection_norm _) A k hA (by simpa using hk)
  refine ⟨W,hW,?_⟩
  intro x r hx
  have he : L (renGraphShear b Δ U x-c)=renPerpendicular v x-renPerpendicular v c := by
    rw [map_sub]
    change ((ℝ ∙ v)ᗮ.orthogonalProjection (renGraphShear b Δ U x):E)-((ℝ ∙ v)ᗮ.orthogonalProjection c:E)=_
    rw [renOrthProj_perpendicular_eq v _ hv,renOrthProj_perpendicular_eq v _ hv,renGraphShear_perp]
  have hh := (hband (renGraphShear b Δ U x-c)).trans hx
  rw [he] at hh
  exact hh

/-- Ball bounds transfer through the original shear with no loss at
all in radius on pullback, since the original orthogonal projection
is the contractive inverse. -/
theorem renGraphShear_ball_pullback
    (b : OrthonormalBasis (Fin d) ℝ E) (Δ : ℝ) (U : RenGraphNetTube d)
    (x c : E) (r : ℝ) (h : ‖renGraphShear b Δ U x-c‖≤r) :
    ‖renPerpendicular (U.physicalAxis b Δ) x-renPerpendicular (U.physicalAxis b Δ) c‖≤r := by
  rw [←renGraphShear_perp b Δ U x,renPerpendicular_sub]
  exact (renPerpendicular_unit_contraction (U.physicalAxis b Δ) _ (U.physicalAxis_unit b Δ)).trans h

end
end Falconer
