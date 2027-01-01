import Falconer.RenGraphDualNice
import Falconer.RenActualGraphPlateTests

namespace Falconer
noncomputable section
open Classical Set Metric
open scoped InnerProductSpace
variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)

/-- Every actual line through two separated original points has small
normal component relative to their chord. No hypotheses on tube
families or multiplicities enter this lemma. -/
theorem ren_pair_axis_projection
    (a v x y : E) (s t e ρ : ℝ)
    (hv : ‖v‖=1) (he : 0≤e) (hρ : 0<ρ)
    (hsep : ρ≤‖y-x‖)
    (hx : ‖x-(a+s • v)‖≤e) (hy : ‖y-(a+t • v)‖≤e) :
    ‖(ℝ ∙ (y-x))ᗮ.orthogonalProjection v‖≤4*e/ρ := by
  let W := ℝ ∙ (y-x)
  let L := Wᗮ.orthogonalProjection
  have hnorm (z : E) : ‖L z‖≤‖z‖ :=
    (L.le_opNorm _).trans (by simpa using mul_le_mul_of_nonneg_right Wᗮ.orthogonalProjection_norm_le (norm_nonneg z))
  have hres : ‖y-x-(t-s) • v‖≤2*e := by
    rw [show y-x-(t-s) • v=(y-(a+t • v))-(x-(a+s • v)) by rw [sub_smul]; abel]
    exact (norm_sub_le _ _).trans (by linarith)
  have hLv : L (y-x)=0 := Submodule.orthogonalProjection_mem_subspace_orthogonalComplement_eq_zero
    (W.le_orthogonal_orthogonal (Submodule.mem_span_singleton_self _))
  change ‖L v‖≤_
  by_cases hcase : |t-s|≤ρ/2
  · have hh := norm_add_le (y-x-(t-s) • v) ((t-s) • v)
    rw [sub_add_cancel,norm_smul,Real.norm_eq_abs,hv,mul_one] at hh
    have hE : 1≤4*e/ρ := (le_div_iff₀ hρ).mpr (by linarith)
    exact ((hnorm v).trans_eq hv).trans hE
  · have hh := hnorm (y-x-(t-s) • v)
    rw [map_sub,hLv,map_smul,zero_sub,norm_neg,norm_smul,Real.norm_eq_abs] at hh
    have h1 : (ρ/2)*‖L v‖≤2*e :=
      (mul_le_mul_of_nonneg_right (le_of_not_ge hcase) (norm_nonneg _)).trans (hh.trans hres)
    exact (le_div_iff₀ hρ).mpr (by nlinarith)

/-- A common line through separated x,y is actually contained in an
affine rank-one plate about x and their chord, with width O(e/ρ). -/
theorem ren_pair_line_plate_inside
    (a v x y : E) (s t e ef B ρ : ℝ)
    (hv : ‖v‖=1) (he : 0≤e) (hρ : 0<ρ)
    (hsep : ρ≤‖y-x‖) (hs : |s|≤B)
    (hx : ‖x-(a+s • v)‖≤e) (hy : ‖y-(a+t • v)‖≤e) :
    renPlateTubeInside a v ef (ℝ ∙ (y-x))ᗮ.orthogonalProjection x
      (ef+e+(1+B)*(4*e/ρ)) := by
  let W := ℝ ∙ (y-x)
  let L := Wᗮ.orthogonalProjection
  have hnorm (z : E) : ‖L z‖≤‖z‖ :=
    (L.le_opNorm _).trans (by simpa using mul_le_mul_of_nonneg_right Wᗮ.orthogonalProjection_norm_le (norm_nonneg z))
  have hLv := ren_pair_axis_projection a v x y s t e ρ hv he hρ hsep hx hy
  have hB : 0≤B := (abs_nonneg _).trans hs
  intro z hz
  obtain ⟨u,hu,hzu⟩ := hz
  change ‖L (z-x)‖≤_
  have heq : z-x=(z-(a+u • v))-(x-(a+s • v))+(u-s) • v := by rw [sub_smul]; abel
  rw [heq,map_add,map_sub,map_smul]
  have h1 := norm_sub_le (L (z-(a+u • v))) (L (x-(a+s • v)))
  have h2 := norm_add_le (L (z-(a+u • v))-L (x-(a+s • v))) ((u-s) • L v)
  have h3 : ‖(u-s) • L v‖≤(1+B)*(4*e/ρ) := by
    rw [norm_smul,Real.norm_eq_abs]
    exact mul_le_mul ((abs_sub u s).trans (add_le_add hu hs)) hLv (norm_nonneg _) (by linarith)
  linarith [hnorm (z-(a+u • v)),hnorm (x-(a+s • v))]

/-- Exact graph hit gives a signed actual unit-line parameter bounded
by physical point norm; the error is 2d times the hit width. -/
theorem renGraph_line_parameter (b : OrthonormalBasis (Fin d) ℝ E)
    (o : Fin d → ℝ) (δ C B : ℝ) (hδ : 0<δ) (hC : 0≤C)
    (p : Fin d → ℤ) (T : RenGraphNetTube d)
    (hB : ‖renSampleCellCorner b o δ p‖≤B)
    (hhit : T.hit δ (C*δ) (RenGraphNetTube.gridPoint o δ p)) :
    ∃ t : ℝ, |t|≤B ∧
      ‖renSampleCellCorner b o δ p-(T.physicalPerpAnchor b δ+t • T.physicalAxis b δ)‖≤2*(d:ℝ)*(C*δ) := by
  let x := renSampleCellCorner b o δ p
  let a := T.physicalAnchor b δ
  let v := T.physicalAxis b δ
  let a' := T.physicalPerpAnchor b δ
  have hv : ‖v‖=1 := T.physicalAxis_unit b δ
  have ha : ⟪a',v⟫_ℝ=0 := renPerpendicular_inner_zero v a hv
  have hh := T.physical_hit b δ (C*δ) (by positivity) _ hhit
  change x∈renAnchorTube v a (2*(d:ℝ)*(C*δ)) at hh
  have hh' : x∈renAnchorTube v a' (2*(d:ℝ)*(C*δ)) := by
    change x∈renAnchorTube v (renPerpendicular v a) _
    rwa [renAnchorTube_canonical_anchor _ _ _ hv]
  refine ⟨⟪x-a',v⟫_ℝ,?_,?_⟩
  · rw [inner_sub_left,ha,sub_zero]
    exact (abs_real_inner_le_norm x v).trans (by rw [hv,mul_one]; exact hB)
  · change ‖x-(a'+⟪x-a',v⟫_ℝ • v)‖≤_
    rw [←sub_sub]
    exact hh'

/-- Every common actual fine graph hit belongs to the true rank-one
chord plate at width K δ/ρ. The original local tube Frostman test,
rather than arbitrary graph multiplicity, can now bound it. -/
theorem renGraph_pair_plate_inside
    (b : OrthonormalBasis (Fin d) ℝ E) (o : Fin d → ℝ)
    {δ C B ρ : ℝ} (hδ : 0<δ) (hC : 0≤C) (hB : 0≤B)
    (hρ : 0<ρ) (hρ1 : ρ≤1)
    (p p' : Fin d → ℤ) (T : RenGraphNetTube d)
    (hp : ‖renSampleCellCorner b o δ p‖≤B)
    (hp' : ‖renSampleCellCorner b o δ p'‖≤B)
    (hsep : ρ≤‖renSampleCellCorner b o δ p'-renSampleCellCorner b o δ p‖)
    (hHit : T.hit δ (C*δ) (RenGraphNetTube.gridPoint o δ p))
    (hHit' : T.hit δ (C*δ) (RenGraphNetTube.gridPoint o δ p')) :
    renPlateTubeInside (T.physicalPerpAnchor b δ) (T.physicalAxis b δ) (2*(d:ℝ)*(C+1)*δ)
      (ℝ ∙ (renSampleCellCorner b o δ p'-renSampleCellCorner b o δ p))ᗮ.orthogonalProjection
      (renSampleCellCorner b o δ p)
      ((2*(d:ℝ)*(2*C+1)+8*(1+B)*d*C)*(δ/ρ)) := by
  obtain ⟨s,hs,hx⟩ := renGraph_line_parameter b o δ C B hδ hC p T hp hHit
  obtain ⟨t,ht,hy⟩ := renGraph_line_parameter b o δ C B hδ hC p' T hp' hHit'
  have hh := ren_pair_line_plate_inside (T.physicalPerpAnchor b δ) (T.physicalAxis b δ)
    (renSampleCellCorner b o δ p) (renSampleCellCorner b o δ p') s t
    (2*(d:ℝ)*(C*δ)) (2*(d:ℝ)*(C+1)*δ) B ρ (T.physicalAxis_unit b δ)
    (by positivity) hρ hsep hs hx hy
  apply renPlateTubeInside_mono _ _ _ _ _ ?_ hh
  have h1 : δ≤δ/ρ := (le_div_iff₀ hρ).mpr (by nlinarith [mul_le_mul_of_nonneg_left hρ1 hδ.le])
  have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0≤2*(d:ℝ)*(2*C+1))
  calc
    _ = (2*(d:ℝ)*(2*C+1))*δ+8*(1+B)*d*C*(δ/ρ) := by ring
    _ ≤ _ := by nlinarith

end
end Falconer
