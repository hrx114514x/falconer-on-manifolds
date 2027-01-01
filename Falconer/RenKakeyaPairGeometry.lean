import Falconer.RenKakeyaGram

/-! Direct Euclidean two-cylinder geometry. The wedge factor is the
normal component of one unit axis to the other. -/
namespace Falconer
noncomputable section
open Set MeasureTheory Metric
open scoped ENNReal RealInnerProductSpace BigOperators
open Classical

variable {d : ℕ}

theorem renPerpendicular_unit_inner_zero (w z : RenKakeyaSpace d) (hw : ‖w‖ = 1) :
    ⟪renPerpendicular w z,w⟫ = 0 := by
  rw [renPerpendicular,inner_sub_left,real_inner_smul_left,real_inner_self_eq_norm_sq,hw]
  ring

theorem renPerpendicular_unit_sq (w z : RenKakeyaSpace d) (hw : ‖w‖ = 1) :
    ‖renPerpendicular w z‖^2 = ‖z‖^2-⟪z,w⟫^2 := by
  have he : z = renPerpendicular w z + ⟪z,w⟫ • w := by
    rw [renPerpendicular,sub_add_cancel]
  have hs := norm_add_sq_real (renPerpendicular w z) (⟪z,w⟫ • w)
  rw [real_inner_smul_right,renPerpendicular_unit_inner_zero w z hw,mul_zero,mul_zero,← he,
    norm_smul,Real.norm_eq_abs,hw,mul_one,sq_abs] at hs
  linarith

theorem renKakeyaWedge_two_eq (w : Fin 2 → RenKakeyaSpace d)
    (hw : ∀ i, ‖w i‖ = 1) :
    renKakeyaWedge w = ENNReal.ofReal ‖renPerpendicular (w 1) (w 0)‖ := by
  rw [renKakeyaWedge_eq_gram,Matrix.det_fin_two]
  unfold renGram
  rw [real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq,hw 0,hw 1]
  rw [show ⟪w 1,w 0⟫ = ⟪w 0,w 1⟫ from real_inner_comm _ _]
  have hp := renPerpendicular_unit_sq (w 1) (w 0) (hw 1)
  rw [hw 0] at hp
  have he : (1:ℝ)^2*1^2-⟪w 0,w 1⟫*⟪w 0,w 1⟫ =
      ‖renPerpendicular (w 1) (w 0)‖^2 := by nlinarith
  rw [he,Real.sqrt_sq (norm_nonneg _)]

/-- Differences of points in one unit cylinder have perpendicular
residual at most two. -/
theorem renAnchorTube_pair_normal (w a x p : RenKakeyaSpace d)
    (hx : x ∈ renAnchorTube w a 1) (hp : p ∈ renAnchorTube w a 1) :
    ‖renPerpendicular w (x-p)‖ ≤ 2 := by
  change ‖renPerpendicular w (x-a)‖ ≤ 1 at hx
  change ‖renPerpendicular w (p-a)‖ ≤ 1 at hp
  rw [show x-p = (x-a)-(p-a) by abel,← renPerpendicular_sub]
  linarith [norm_sub_le (renPerpendicular w (x-a)) (renPerpendicular w (p-a))]

/-- When the two cylinders cross at nonzero angle, all points in their
intersection lie within 4/wedge in the u coordinate and within two
in orthogonal coordinates, about any chosen intersection point. -/
theorem renKakeyaPair_axial_bound (u v z : RenKakeyaSpace d)
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (hpu : ‖renPerpendicular u z‖ ≤ 2)
    (hpv : ‖renPerpendicular v z‖ ≤ 2) :
    |⟪z,u⟫| * ‖renPerpendicular v u‖ ≤ 4 := by
  have he : z-renPerpendicular u z = ⟪z,u⟫ • u := by
    unfold renPerpendicular
    abel
  have hm : ‖renPerpendicular v (renPerpendicular u z)‖ ≤ 2 :=
    (renPerpendicular_unit_contraction _ _ hv).trans hpu
  calc
    _ = ‖⟪z,u⟫ • renPerpendicular v u‖ := by rw [norm_smul,Real.norm_eq_abs]
    _ = ‖renPerpendicular v (z-renPerpendicular u z)‖ := by
      rw [he,renPerpendicular_smul_real]
    _ = ‖renPerpendicular v z-renPerpendicular v (renPerpendicular u z)‖ := by
      rw [← renPerpendicular_sub]
    _ ≤ _ := (norm_sub_le _ _).trans (by linarith)

end
end Falconer
