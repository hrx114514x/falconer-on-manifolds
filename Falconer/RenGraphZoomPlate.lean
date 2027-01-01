import Falconer.RenGraphZoomGeometry
import Falconer.RenGraphCoarsePlate

namespace Falconer
noncomputable section
open Classical Set Metric
open scoped InnerProductSpace
variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)

namespace RenGraphNetTube

theorem zoomTag_axis_bound (b : OrthonormalBasis (Fin d) ℝ E)
    {δ Δ : ℝ} (hδ : 0<δ) (hΔ : 0<Δ) (a : Fin d → ℝ)
    (T : RenGraphNetTube d) :
    ‖(T.zoomTag δ Δ a).physicalAxis b (δ/Δ)-T.physicalAxis b δ‖≤2*(d:ℝ)*(δ/Δ) := by
  unfold physicalAxis
  rw [zoomTag_sl]
  exact coarseTag_axis_bound b (δ:=δ) (div_pos hδ hΔ) T

/-- Raw physical intercept identity under true affine zoom, up to
the new rounding error pulled back to the original mesh δ. -/
theorem zoomTag_raw_anchor_error (b : OrthonormalBasis (Fin d) ℝ E)
    {δ Δ : ℝ} (hδ : 0<δ) (hΔ : 0<Δ) (a : Fin d → ℝ)
    (T : RenGraphNetTube d) :
    ‖renGraphLift b a + Δ • (T.zoomTag δ Δ a).physicalAnchor b (δ/Δ) -
        (T.physicalAnchor b δ + a T.chart • renGraphLift b (T.sl δ))‖≤(d:ℝ)*δ := by
  let Z := T.zoomTag δ Δ a
  let err := a+Δ • Z.it (δ/Δ) - (T.it δ + a T.chart • T.sl δ)
  have hcoord : ∀ i, |err i|≤δ := by
    intro i
    have he : err i=Δ*(Z.it (δ/Δ) i-(T.it δ i+T.sl δ i*a T.chart-a i)/Δ) := by
      change a i+Δ*Z.it (δ/Δ) i-(T.it δ i+a T.chart*T.sl δ i)=_
      field_simp [hΔ.ne']
      ring
    rw [he,abs_mul,abs_of_pos hΔ]
    have hh := zoomTag_it_error hδ hΔ a T i
    exact (mul_le_mul_of_nonneg_left hh hΔ.le).trans_eq (by field_simp)
  have h := renGraphLift_coord_bound b err hδ.le hcoord
  simp only [err,renGraphLift_add,renGraphLift_sub,renGraphLift_smul] at h
  exact h

set_option maxHeartbeats 500000 in
/-- The exact affine-zoom plate test pulls back to the original fine
tube test at a proportional angular width. Original tube directions
are not spatially compressed: the unit longitudinal segment is
handled by the true plane residual of both rounded axes. -/
theorem zoomTag_plate_pullback (b : OrthonormalBasis (Fin d) ℝ E)
    {δ Δ r B Bf Bz Cf ez : ℝ}
    (hδ : 0<δ) (hΔ : 0<Δ) (hΔ1 : Δ≤1) (hr : δ/Δ≤r)
    (hB : 0≤B) (hBf : 0≤Bf) (hBz : 0≤Bz) (hCf : 0≤Cf) (hez : 0≤ez)
    (a : Fin d → ℝ) (T : RenGraphNetTube d)
    (ha : |a T.chart|≤B) (hs : ∀ i, |T.sl δ i|≤2)
    (hA : ‖T.physicalAnchor b δ‖≤Bf)
    (hZ : ‖(T.zoomTag δ Δ a).physicalAnchor b (δ/Δ)‖≤Bz)
    (c : E) (W : Submodule ℝ E)
    (hInside : renPlateTubeInside ((T.zoomTag δ Δ a).physicalPerpAnchor b (δ/Δ))
      ((T.zoomTag δ Δ a).physicalAxis b (δ/Δ)) ez Wᗮ.orthogonalProjection c r) :
    renPlateTubeInside (T.physicalPerpAnchor b δ) (T.physicalAxis b δ) (Cf*δ)
      Wᗮ.orthogonalProjection (renGraphLift b a+Δ • c)
      ((1+Bz+(2*(d:ℝ)*B+Bf+1)*(1+2*d)+d+Cf)*r) := by
  let Z := T.zoomTag δ Δ a
  let v := T.physicalAxis b δ
  let w := Z.physicalAxis b (δ/Δ)
  let A := renGraphLift b a
  let a₀ := T.physicalAnchor b δ
  let a₁ := Z.physicalAnchor b (δ/Δ)
  let v₀ := renGraphLift b (T.sl δ)
  let vA := T.physicalPerpAnchor b δ
  let wA := Z.physicalPerpAnchor b (δ/Δ)
  let L := Wᗮ.orthogonalProjection
  have hr' : 0<r := (div_pos hδ hΔ).trans_le hr
  have hδr : δ≤r := (le_div_iff₀ hΔ).mpr (by nlinarith [mul_le_mul_of_nonneg_left hΔ1 hδ.le]) |>.trans hr
  have hnormL (x : E) : ‖L x‖≤‖x‖ := (L.le_opNorm x).trans
    (by simpa using mul_le_mul_of_nonneg_right Wᗮ.orthogonalProjection_norm_le (norm_nonneg x))
  have hv : ‖v‖=1 := T.physicalAxis_unit b δ
  have hw : ‖w‖=1 := Z.physicalAxis_unit b (δ/Δ)
  have hwL : ‖L w‖≤r := by
    rw [renGraph_plane_residual_eq]
    exact renGraph_plate_axis b _ ez r hez Z c W hInside
  have hvL : ‖L v‖≤(1+2*(d:ℝ))*r := by
    have h := zoomTag_axis_bound b hδ hΔ a T
    have h1 : ‖L (v-w)‖≤2*(d:ℝ)*(δ/Δ) := (hnormL _).trans (by simpa [v,w,norm_sub_rev] using h)
    calc
      _ ≤ ‖L (v-w)‖+‖L w‖ := by
        rw [map_sub]
        simpa using norm_add_le (L v-L w) (L w)
      _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_left hr (show 0≤2*(d:ℝ) by positivity)]
  have hcL : ‖L (wA-c)‖≤r := by
    exact hInside wA ⟨0,by norm_num,by change ‖wA-(wA+0 • w)‖≤ez; simpa using hez⟩
  have hv₀ : ‖v₀‖≤2*(d:ℝ) := by
    simpa [v₀,mul_comm] using renGraphLift_coord_bound b (T.sl δ) (by norm_num : 0≤(2:ℝ)) hs
  have hv₀eq : v₀=‖v₀‖ • v := T.physicalRawAxis_eq b δ
  let e := A+Δ • a₁-(a₀+a T.chart • v₀)
  have herr : ‖e‖≤(d:ℝ)*δ := zoomTag_raw_anchor_error b hδ hΔ a T
  have hI₀ : |⟪a₀,v⟫_ℝ|≤Bf := by
    have h := abs_real_inner_le_norm a₀ v
    rw [hv,mul_one] at h
    exact h.trans hA
  have hI₁ : |⟪a₁,w⟫_ℝ|≤Bz := by
    have h := abs_real_inner_le_norm a₁ w
    rw [hw,mul_one] at h
    exact h.trans hZ
  intro y hy
  obtain ⟨s,hs1,hnear⟩ := hy
  let u := y-(vA+s • v)
  have heq : y-(A+Δ • c)=u + Δ • (wA-c)+ (Δ*⟪a₁,w⟫_ℝ) • w +
      (s-a T.chart*‖v₀‖-⟪a₀,v⟫_ℝ) • v-e := by
    have h1 : wA=a₁-⟪a₁,w⟫_ℝ • w := rfl
    have h2 : vA=a₀-⟪a₀,v⟫_ℝ • v := rfl
    rw [h1]
    simp only [u,e,smul_sub,smul_smul,sub_smul,h2]
    rw [show a T.chart • v₀ = (a T.chart*‖v₀‖) • v by
      conv_lhs => rw [hv₀eq]
      rw [smul_smul]]
    abel
  have hcoef : |s-a T.chart*‖v₀‖-⟪a₀,v⟫_ℝ|≤2*(d:ℝ)*B+Bf+1 := by
    have h1 := abs_sub (s-a T.chart*‖v₀‖) ⟪a₀,v⟫_ℝ
    have h2 := abs_sub s (a T.chart*‖v₀‖)
    have h3 : |a T.chart*‖v₀‖|≤B*(2*(d:ℝ)) := by
      rw [abs_mul,abs_of_nonneg (norm_nonneg v₀)]
      exact mul_le_mul ha hv₀ (norm_nonneg _) hB
    linarith
  have huL : ‖L u‖≤Cf*r :=
    (hnormL _).trans (hnear.trans (mul_le_mul_of_nonneg_left hδr hCf))
  have hΔc : ‖Δ • L (wA-c)‖≤r := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos hΔ]
    exact (mul_le_mul hΔ1 hcL (norm_nonneg _) (by norm_num)).trans_eq (one_mul _)
  have hwcoef : ‖(Δ*⟪a₁,w⟫_ℝ) • L w‖≤Bz*r := by
    rw [norm_smul,Real.norm_eq_abs,abs_mul,abs_of_pos hΔ]
    have h := mul_le_mul hΔ1 hI₁ (abs_nonneg _) (by norm_num : (0:ℝ)≤1)
    exact mul_le_mul (by simpa using h) hwL (norm_nonneg _) hBz
  have hvcoef : ‖(s-a T.chart*‖v₀‖-⟪a₀,v⟫_ℝ) • L v‖≤
      (2*(d:ℝ)*B+Bf+1)*((1+2*(d:ℝ))*r) := by
    rw [norm_smul,Real.norm_eq_abs]
    exact mul_le_mul hcoef hvL (norm_nonneg _) (by positivity)
  have heL : ‖L e‖≤(d:ℝ)*r := (hnormL _).trans (herr.trans (mul_le_mul_of_nonneg_left hδr (Nat.cast_nonneg _)))
  change ‖L (y-(A+Δ • c))‖≤_
  rw [heq,map_sub,map_add,map_add,map_add,map_smul,map_smul,map_smul]
  have hn1 := norm_add_le (L u) (Δ • L (wA-c))
  have hn2 := norm_add_le (L u+Δ • L (wA-c)) ((Δ*⟪a₁,w⟫_ℝ) • L w)
  have hn3 := norm_add_le (L u+Δ • L (wA-c)+(Δ*⟪a₁,w⟫_ℝ) • L w)
    ((s-a T.chart*‖v₀‖-⟪a₀,v⟫_ℝ) • L v)
  have hn4 := norm_sub_le (L u+Δ • L (wA-c)+(Δ*⟪a₁,w⟫_ℝ) • L w+
    (s-a T.chart*‖v₀‖-⟪a₀,v⟫_ℝ) • L v) (L e)
  linarith

end RenGraphNetTube
end
end Falconer
