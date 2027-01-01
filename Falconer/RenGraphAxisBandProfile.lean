import Falconer.RenGraphPairPlate
import Falconer.RenGraphNiceTransfers

namespace Falconer
noncomputable section
open Classical Set Metric
variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)

/-- Reverse transfer from a physical axis band to a true affine
plate for lines all incident to the same original point. -/
theorem ren_axis_band_to_affine_plate
    (a v x : E) (W : Submodule ℝ E) (s e ef B r : ℝ)
    (hs : |s|≤B) (hx : ‖x-(a+s • v)‖≤e)
    (hv : ‖Wᗮ.orthogonalProjection v‖≤r) :
    renPlateTubeInside a v ef Wᗮ.orthogonalProjection x (ef+e+(1+B)*r) := by
  let L := Wᗮ.orthogonalProjection
  have hnorm (z : E) : ‖L z‖≤‖z‖ :=
    (L.le_opNorm _).trans (by simpa using mul_le_mul_of_nonneg_right Wᗮ.orthogonalProjection_norm_le (norm_nonneg z))
  have hB : 0≤B := (abs_nonneg _).trans hs
  intro z hz
  obtain ⟨u,hu,hzu⟩ := hz
  change ‖L (z-x)‖≤_
  have heq : z-x=(z-(a+u • v))-(x-(a+s • v))+(u-s) • v := by rw [sub_smul]; abel
  rw [heq,map_add,map_sub,map_smul]
  have h1 := norm_sub_le (L (z-(a+u • v))) (L (x-(a+s • v)))
  have h2 := norm_add_le (L (z-(a+u • v))-L (x-(a+s • v))) ((u-s) • L v)
  have h3 : ‖(u-s) • L v‖≤(1+B)*r := by
    rw [norm_smul,Real.norm_eq_abs]
    exact mul_le_mul ((abs_sub u s).trans (add_le_add hu hs)) hv (norm_nonneg _) (by linarith)
  linarith [hnorm (z-(a+u • v)),hnorm (x-(a+s • v))]

def renGraphAxisBandCost (d : ℕ) (B C : ℝ) : ℝ := 1+B+2*(d:ℝ)*(2*C+1)

/-- Actual local selected tubes, each through its same coarse point,
carry a true axis-plane counting law under the actual affine plate
profile. No deduplication of directions is necessary: the sampling
law counts original tube labels with multiplicity. -/
theorem renGraph_axis_band_profile
    (b : OrthonormalBasis (Fin d) ℝ E) {δ B C : ℝ}
    (hδ : 0<δ) (hB : 0≤B) (hC : 0≤C)
    (o : Fin d → ℝ) (P : Finset (Fin d → ℤ)) (T : Finset (RenGraphNetTube d))
    (F : (Fin d → ℤ) → Finset (RenGraphNetTube d)) (D m : ℕ) (K q : ℝ)
    (hK : 1≤K) (hq : 0≤q)
    (hgeom : renGraphNiceGeometry b δ B C o P T F D)
    (hplate : renGraphPlateProfile b δ C P F D m K q)
    (p : Fin d → ℤ) (hp : p∈P) (W : Submodule ℝ E) (hW : Module.finrank ℝ W=m)
    (r : ℝ) (hr : δ≤r) :
    (((F p).filter fun u=>‖Wᗮ.orthogonalProjection (u.physicalAxis b δ)‖≤r).card:ℝ)≤
      (K*(renGraphAxisBandCost d B C)^q)*D*r^q := by
  let A := renGraphAxisBandCost d B C
  have hA : 1≤A := by dsimp [A,renGraphAxisBandCost]; nlinarith
  have hA0 : 0<A := by linarith
  have hr0 : 0<r := hδ.trans_le hr
  have hAr : r≤A*r := by simpa using mul_le_mul_of_nonneg_right hA hr0.le
  by_cases hsmall : A*r≤1
  · have hs : (F p).filter (fun u=>‖Wᗮ.orthogonalProjection (u.physicalAxis b δ)‖≤r)⊆
        renGraphLocalPlateTest b δ (2*(d:ℝ)*(C+1)*δ) (renSampleCellCorner b o δ p) W (A*r) (F p) := by
      intro u hu
      obtain ⟨hu,hax⟩ := Finset.mem_filter.mp hu
      obtain ⟨s,hs,hx⟩ := renGraph_line_parameter b o δ C B hδ hC p u (hgeom.2.2.1 p hp) ((hgeom.2.2.2.2 p hp).2.2 u hu)
      have hh := ren_axis_band_to_affine_plate (u.physicalPerpAnchor b δ) (u.physicalAxis b δ)
        (renSampleCellCorner b o δ p) W s (2*(d:ℝ)*(C*δ)) (2*(d:ℝ)*(C+1)*δ) B r hs hx hax
      refine Finset.mem_filter.mpr ⟨hu,renPlateTubeInside_mono _ _ _ _ _ ?_ hh⟩
      dsimp [A,renGraphAxisBandCost]
      nlinarith [mul_le_mul_of_nonneg_left hr (show 0≤2*(d:ℝ)*(2*C+1) by positivity)]
    have hc := hplate p hp (renSampleCellCorner b o δ p) W hW (A*r) (hr.trans hAr) hsmall
    exact (show (((F p).filter fun u=>‖Wᗮ.orthogonalProjection (u.physicalAxis b δ)‖≤r).card:ℝ)≤
      (renGraphLocalPlateTest b δ (2*(d:ℝ)*(C+1)*δ) (renSampleCellCorner b o δ p) W (A*r) (F p)).card by exact_mod_cast Finset.card_le_card hs).trans
        (hc.trans_eq (by rw [Real.mul_rpow hA0.le hr0.le]; ring))
  · have hh : (((F p).filter fun u=>‖Wᗮ.orthogonalProjection (u.physicalAxis b δ)‖≤r).card:ℝ)≤D := by
      rw [←(hgeom.2.2.2.2 p hp).2.1]
      exact_mod_cast Finset.card_filter_le _ _
    have hk : 1≤K*(A*r)^q := one_le_mul_of_one_le_of_one_le hK (Real.one_le_rpow (le_of_not_ge hsmall) hq)
    calc
      _ ≤ _ := hh
      _ ≤ (K*(A*r)^q)*D := by simpa using mul_le_mul_of_nonneg_right hk (Nat.cast_nonneg _)
      _ = _ := by rw [Real.mul_rpow hA0.le hr0.le]; ring

end
end Falconer
