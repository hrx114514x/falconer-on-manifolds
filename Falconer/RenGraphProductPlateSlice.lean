import Falconer.RenGraphProductHit
import Falconer.RenGraphPairPlate
import Falconer.RenTransversePlaneSlice

namespace Falconer
noncomputable section
open Classical Set Metric
open scoped InnerProductSpace
variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)

/-- The true physical unit axis of a common-chart bounded-slope
tube has longitudinal component at least 1/d. -/
theorem renGraph_axis_vertical_lower
    (b : OrthonormalBasis (Fin d) ℝ E) (δ : ℝ) (t : RenGraphNetTube d)
    (hs : ∀ i,|t.sl δ i| ≤ 1) :
    1/(d:ℝ) ≤ b.repr (t.physicalAxis b δ) t.chart := by
  let s := renGraphLift b (t.sl δ)
  have hs0 : 0<‖s‖ := norm_pos_iff.mpr (t.physicalRawAxis_ne_zero b δ)
  have hn : ‖s‖ ≤ (d:ℝ) := (renGraphLift_coord_bound b _ (by norm_num) hs).trans_eq (mul_one _)
  have hd : 0<(d:ℝ) := hs0.trans_le hn
  have he : b.repr (t.physicalAxis b δ) t.chart=‖s‖⁻¹ := by
    unfold RenGraphNetTube.physicalAxis renUnit
    rw [map_smul]
    change ‖s‖⁻¹*b.repr s t.chart=_
    rw [renGraphLift_coord,show t.sl δ t.chart=1 by simp [RenGraphNetTube.sl],mul_one]
  rw [he]
  simpa [one_div] using one_div_le_one_div_of_le hs0 hn

/-- All actual graph points incident to a physical tube contained
in an affine rank-k plate lie in a fixed enlargement of that plate.
Works for bounded physical point norm B despite the plate's
unit longitudinal segment convention. -/
theorem renGraph_hit_inside_parent_plate
    (b : OrthonormalBasis (Fin d) ℝ E) {δ C B e r : ℝ}
    (hδ : 0<δ) (hC : 0 ≤ C) (he : 0 ≤ e) (hr : δ ≤ r)
    (o : Fin d → ℝ) (p : Fin d → ℤ) (t : RenGraphNetTube d) (c : E) (W : Submodule ℝ E)
    (hB : ‖renSampleCellCorner b o δ p‖ ≤ B)
    (hhit : t.hit δ (C*δ) (RenGraphNetTube.gridPoint o δ p))
    (hInside : renPlateTubeInside (t.physicalPerpAnchor b δ) (t.physicalAxis b δ)
      e Wᗮ.orthogonalProjection c r) :
    ‖Wᗮ.orthogonalProjection (renSampleCellCorner b o δ p-c)‖ ≤ (1+B+2*(d:ℝ)*C)*r := by
  let a := t.physicalPerpAnchor b δ
  let v := t.physicalAxis b δ
  let x := renSampleCellCorner b o δ p
  let L := Wᗮ.orthogonalProjection
  obtain ⟨s,hs,hx⟩ := renGraph_line_parameter b o δ C B hδ hC p t hB hhit
  have hA : ‖L (a-c)‖ ≤ r := hInside a ⟨0,by norm_num,by simpa [a] using he⟩
  have hV : ‖L v‖ ≤ r := by
    rw [renGraph_plane_residual_eq]
    exact renGraph_plate_axis b δ e r he t c W hInside
  have hn (z : E) : ‖L z‖ ≤ ‖z‖ := (L.le_opNorm _).trans
    (by simpa using mul_le_mul_of_nonneg_right Wᗮ.orthogonalProjection_norm_le (norm_nonneg z))
  have hB0 : 0 ≤ B := (norm_nonneg _).trans hB
  have heq : x-c=(x-(a+s • v))+(a-c)+s • v := by abel
  change ‖L (x-c)‖ ≤ _
  rw [heq,map_add,map_add,map_smul]
  have h1 := norm_add_le (L (x-(a+s • v))) (L (a-c))
  have h2 := norm_add_le (L (x-(a+s • v))+L (a-c)) (s • L v)
  have h3 : ‖s • L v‖ ≤ B*r := by rw [norm_smul,Real.norm_eq_abs]; exact mul_le_mul hs hV (norm_nonneg _) hB0
  linarith [hn (x-(a+s • v)),mul_le_mul_of_nonneg_left hr (by positivity : 0 ≤ 2*(d:ℝ)*C)]

/-- For one actual nonempty family of same-chart product tubes
inside an affine rank-(k+1) plate with small width r, all incident
product points at a fixed longitudinal y pull back to an actual
rank-k affine transverse plate with explicit enlargement. -/
theorem renGraph_product_plate_slice
    (b : OrthonormalBasis (Fin d) ℝ E) (δ C B e r : ℝ)
    (hδ : 0<δ) (hC : 0 ≤ C) (hB : 0 ≤ B) (he : 0 ≤ e) (hr : δ ≤ r)
    (U : RenGraphNetTube d) (o : Fin d → ℝ) (y : ℤ)
    (W : Submodule ℝ E) (k : ℕ) (hW : Module.finrank ℝ W=k+1) (hk : k ≤ d)
    (c : E) (t₀ : RenGraphNetTube d)
    (hc₀ : t₀.chart=U.chart) (hs₀ : ∀ i,|t₀.sl δ i| ≤ 1)
    (hInside₀ : renPlateTubeInside (t₀.physicalPerpAnchor b δ) (t₀.physicalAxis b δ)
      e Wᗮ.orthogonalProjection c r)
    (hsmall : r ≤ 1/(2*(d:ℝ))) :
    ∃ V : Submodule ℝ E,∃ c' : E, Module.finrank ℝ V=k ∧
      ∀ z : Fin d → ℤ,z U.chart=0  →
      ‖renSampleCellCorner b (U.productOrigin o) δ (U.productPoint y z)‖ ≤ B  →
      ∀ t : RenGraphNetTube d,
        t.hit δ (C*δ) (RenGraphNetTube.gridPoint (U.productOrigin o) δ (U.productPoint y z))  →
        renPlateTubeInside (t.physicalPerpAnchor b δ) (t.physicalAxis b δ) e Wᗮ.orthogonalProjection c r  →
        ‖Vᗮ.orthogonalProjection (renSampleCellCorner b 0 δ z-c')‖ ≤
          (1+2*(d:ℝ))*(1+B+2*(d:ℝ)*C)*r := by
  let l : E →L[ℝ] ℝ := innerSL ℝ (b U.chart)
  have hl : ‖l‖ ≤ 1 := by dsimp [l]; rw [innerSL_apply_norm,b.norm_eq_one]
  have hcoord (z : E) : l z=b.repr z U.chart := by
    dsimp [l]; rw [OrthonormalBasis.repr_apply_apply]; rfl
  let v := t₀.physicalAxis b δ
  let w : E := W.orthogonalProjection v
  have hv : ‖v‖=1 := t₀.physicalAxis_unit b δ
  have hw : w∈W := (W.orthogonalProjection v).property
  have hw1 : ‖w‖ ≤ 1 := by
    exact ((W.orthogonalProjection.le_opNorm v).trans
      (by simpa using mul_le_mul_of_nonneg_right W.orthogonalProjection_norm_le (norm_nonneg v))).trans_eq hv
  have hnorm (z : E) : |l z| ≤ ‖z‖ := by
    exact (by simpa [Real.norm_eq_abs] using l.le_opNorm z : |l z| ≤ ‖l‖*‖z‖).trans
      (by simpa using mul_le_mul_of_nonneg_right hl (norm_nonneg z))
  have hvlo : 1/(d:ℝ) ≤ l v := by rw [hcoord,←hc₀]; exact renGraph_axis_vertical_lower b δ t₀ hs₀
  have hd : 0<(d:ℝ) := by exact_mod_cast Nat.zero_lt_of_lt U.chart.isLt
  have hvw : ‖v-w‖ ≤ r := by
    change ‖v-renProjection W v‖ ≤ r
    exact renGraph_plate_axis b δ e r he t₀ c W hInside₀
  have ha : 0<(1/(2*(d:ℝ))) := by positivity
  have hwlo : 1/(2*(d:ℝ)) ≤ |l w| := by
    have hlw := hnorm (v-w)
    rw [map_sub] at hlw
    have hle := (abs_le.mp (hlw.trans hvw)).2
    have heq : (1/(d:ℝ))=2*(1/(2*(d:ℝ))) := by ring
    rw [heq] at hvlo
    exact (show 1/(2*(d:ℝ)) ≤ l w by linarith).trans (le_abs_self _)
  let y₀ := o U.chart+δ*(y:ℝ)
  obtain ⟨V,c₀,hV,hc₀,hSlice⟩ := ren_transverse_plane_slice l hl W k hW (by simpa using hk) w hw hw1 _ ha hwlo c y₀
  let c' := c₀-y₀ • b U.chart
  refine ⟨V,c',hV,?_⟩
  intro z hz hzB t hhit hplate
  let p := U.productPoint y z
  let x := renSampleCellCorner b (U.productOrigin o) δ p
  let x' := renSampleCellCorner b 0 δ z
  have hx : x=x'+y₀ • b U.chart := by
    apply b.repr.injective
    ext i
    unfold x x' renSampleCellCorner
    rw [map_add,map_smul]
    change b.repr (renGraphLift b (RenGraphNetTube.gridPoint (U.productOrigin o) δ p)) i=
      b.repr (renGraphLift b (RenGraphNetTube.gridPoint 0 δ z)) i+y₀*b.repr (b U.chart) i
    rw [renGraphLift_coord,renGraphLift_coord,b.repr_self]
    by_cases hi : i=U.chart
    · subst i
      simp [p,RenGraphNetTube.productPoint,RenGraphNetTube.productOrigin,RenGraphNetTube.gridPoint,hz,y₀]
    · simp [p,RenGraphNetTube.productPoint,RenGraphNetTube.productOrigin,RenGraphNetTube.gridPoint,hi]
  have hlevel : l x=y₀ := by
    rw [hcoord]
    unfold x renSampleCellCorner
    rw [renGraphLift_coord]
    simp [p,RenGraphNetTube.productPoint,RenGraphNetTube.productOrigin,RenGraphNetTube.gridPoint,y₀]
  have hband := renGraph_hit_inside_parent_plate b hδ hC he hr (U.productOrigin o) p t c W hzB hhit hplate
  have hr0 : 0 ≤ r := hδ.le.trans hr
  have hres := hSlice x ((1+B+2*(d:ℝ)*C)*r) (by positivity) hlevel hband
  rw [hx,show x'+y₀ • b U.chart-c₀=x'-c' by dsimp [c']; abel] at hres
  exact hres.trans_eq (by field_simp; ring)

end
end Falconer
