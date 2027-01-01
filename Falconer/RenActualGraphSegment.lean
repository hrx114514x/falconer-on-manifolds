import Falconer.RenActualGraphDraw

/-! Actual bounded segment contained in the Ren plate test geometry.
On a sufficiently small normalized support, every point of the whole
occupied cell is a true line-segment tube witness, not merely an
infinite-line tube witness. -/
namespace Falconer
noncomputable section
open Classical Set Metric MeasureTheory
open scoped ENNReal InnerProductSpace BigOperators

variable {d : ℕ}
local notation "H" => RenGraphSampleSpace d

/-- An incident graph cell with physical center buffer inside the
unit ball is entirely contained in the bounded unit-axis tube
whose anchor is the perpendicular projection of the graph intercept. -/
theorem renGraph_physical_cell_bounded_segment
    (b : OrthonormalBasis (Fin d) ℝ H) (o : Fin d → ℝ)
    {δ C : ℝ} (hδ : 0 < δ) (hC : 0 ≤ C)
    (T : RenGraphNetTube d) (z : Fin d → ℤ)
    (hcenter : ‖renSampleCellCorner b o δ z‖+(d:ℝ)*δ ≤ 1)
    (hHit : T.hit δ (C*δ) (RenGraphNetTube.gridPoint o δ z))
    (x : H) (hAddr : renSampleCellAddress b o δ x = z) :
    ∃ s : ℝ, |s| ≤ 1 ∧
      ‖x-(T.physicalPerpAnchor b δ+s • T.physicalAxis b δ)‖ ≤
        2*(d:ℝ)*(C+1)*δ := by
  let w := T.physicalAxis b δ
  let a := T.physicalAnchor b δ
  let a' := T.physicalPerpAnchor b δ
  have hw : ‖w‖ = 1 := RenGraphNetTube.physicalAxis_unit b δ T
  have ha' : ⟪a',w⟫_ℝ = 0 := renPerpendicular_inner_zero w a hw
  have hh := renSampleCell_corner_near b o hδ x
  rw [hAddr,dist_eq_norm] at hh
  have hnorm : ‖x‖ ≤ 1 := by
    have h := norm_add_le (x-renSampleCellCorner b o δ z) (renSampleCellCorner b o δ z)
    rw [sub_add_cancel] at h
    linarith
  have hHit' : x ∈ renAnchorTube w a (2*(d:ℝ)*(C+1)*δ) :=
    RenGraphNetTube.physical_cell_hit b o hδ hC T z x hAddr hHit
  have hHit'' : x ∈ renAnchorTube w a' (2*(d:ℝ)*(C+1)*δ) := by
    change x ∈ renAnchorTube w (renPerpendicular w a) _
    rwa [renAnchorTube_canonical_anchor _ _ _ hw]
  refine ⟨⟪x-a',w⟫_ℝ,?_,?_⟩
  · rw [inner_sub_left,ha',sub_zero]
    exact (abs_real_inner_le_norm x w).trans (by rw [hw,mul_one]; exact hnorm)
  · change ‖x-(a'+⟪x-a',w⟫_ℝ • w)‖ ≤ _
    rw [← sub_sub]
    exact hHit''

/-- All original sampled occupied cells have the required buffer
when the bounded-support radius plus two cell widths is at most one. -/
theorem renGraph_sample_cell_bounded_segment {p : ℕ}
    (b : OrthonormalBasis (Fin d) ℝ H) (o : Fin d → ℝ)
    {δ C R : ℝ} (hδ : 0 < δ) (hC : 0 ≤ C)
    (x : Fin p → H) (hx : ∀ i, x i ∈ closedBall (0:H) R)
    (hscale : R+2*(d:ℝ)*δ ≤ 1)
    (T : RenGraphNetTube d) (z : Fin d → ℤ) (hz : z ∈ renSampleCells b o δ x)
    (hHit : T.hit δ (C*δ) (RenGraphNetTube.gridPoint o δ z))
    (y : H) (hAddr : renSampleCellAddress b o δ y = z) :
    ∃ s : ℝ, |s| ≤ 1 ∧
      ‖y-(T.physicalPerpAnchor b δ+s • T.physicalAxis b δ)‖ ≤
        2*(d:ℝ)*(C+1)*δ := by
  have h := renGraph_sample_center_norm_bound b o hδ x hx z hz
  exact renGraph_physical_cell_bounded_segment b o hδ hC T z
    (by linarith) hHit y hAddr

end
end Falconer
