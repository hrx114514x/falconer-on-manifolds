import Falconer.RenEndpointCornersTransfer
import Falconer.RenGraphRestrictedSliceMixed

namespace Falconer
noncomputable section
open Classical Finset Set
open scoped Pointwise
variable {d : ℕ}
namespace RenGraphNetTube

/-- Full mixed-set cover bounds imply small actual third affine slices
of the same retained original tube subset, provided all original
endpoint cells belong to the selected reference pair. -/
theorem productSliceCount_from_reference_mixed
    (U : RenGraphNetTube d) (δ a b l : ℝ) (hδ : 0<δ)
    (hl : l≠0) (H : ℕ) (hlH : |l|≤H) (hH : |l|+|1-l|+1≤H)
    (T : Finset (RenGraphNetTube d)) (X Y : Finset (Fin d→ℤ))
    (hX : ∀ t∈T,U.productSliceAddr δ a t∈X)
    (hY : ∀ t∈T,U.productSliceAddr δ b t∈Y) :
    ((T.image (U.productSliceAddr δ (l*a+(1-l)*b))).card:ℝ)≤
      (3:ℝ)^d*(renSliceDilationCost d H)^2*
        renBSGBallNum δ (renEndpointCorners δ X + ((1-l)/l) • renEndpointCorners δ Y) := by
  let X' := renEndpointCorners δ X
  let Y' := renEndpointCorners δ Y
  let R := X'+((1-l)/l) • Y'
  let A := l • X'+(1-l) • Y'
  let c := l*a+(1-l)*b
  let Z := T.image (U.productSliceAddr δ c)
  let Z' := renEndpointCorners δ Z
  let D := renSliceDilationCost d H
  have hD : 0≤D := renSliceDilationCost_nonneg _ _
  have hA : renSliceBounded A := renSliceBounded_add
    (renSliceBounded_smul (renEndpointCorners_bounded δ X) l)
    (renSliceBounded_smul (renEndpointCorners_bounded δ Y) (1-l))
  have hR : renSliceBounded R := renSliceBounded_add
    (renEndpointCorners_bounded δ X) (renSliceBounded_smul (renEndpointCorners_bounded δ Y) ((1-l)/l))
  have he : l • R=A := by
    unfold R A
    rw [renSlice_smul_sum,renSlice_smul_smul,show l*((1-l)/l)=1-l by field_simp]
  have hAC : (renBSGBallNum δ A:ℝ)≤D*renBSGBallNum δ R := by
    rw [←he]
    exact renSlice_ball_dilation hδ R hR l H hlH
  obtain ⟨C,hC,hCc⟩ := renBSGBallNum_attained δ A (renSliceBounded_cover hδ hA)
  obtain ⟨C',hC',hC'c⟩ := renScalarPerturb_cover hδ A Z' H C hC (by
    rintro _ ⟨z,hz,rfl⟩
    obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hz
    let x := renBSGToEuc (U.productSliceCorner δ a t)
    let y := renBSGToEuc (U.productSliceCorner δ b t)
    refine ⟨l • x+(1-l) • y,Set.add_mem_add (Set.smul_mem_smul_set ⟨_,hX t ht,rfl⟩)
      (Set.smul_mem_smul_set ⟨_,hY t ht,rfl⟩),?_⟩
    intro i
    change |U.productSliceCorner δ c t i-U.productSliceMixedCorner δ a b l t i|≤_
    rw [abs_sub_comm]
    exact (productSliceMixedCorner_close U t δ a b l hδ i).trans (mul_le_mul_of_nonneg_right hH hδ.le))
  have hZC : (renBSGBallNum δ Z':ℝ)≤D*renBSGBallNum δ A := by
    have h := (renBSGBallNum_le δ Z' C' hC').trans hC'c
    rw [hCc] at h
    unfold D renSliceDilationCost
    have h' : renBSGBallNum δ Z'≤((2*(H+1)+7)^d*(d+1)^d)*renBSGBallNum δ A := by
      convert h using 1 <;> ring
    exact_mod_cast h'
  have hZ : (Z.card:ℝ)≤(renBSGBallNum δ Z':ℝ)*(3:ℝ)^d := by exact_mod_cast (renEndpointCorners_compare δ hδ Z).2
  change (Z.card:ℝ)≤(3:ℝ)^d*D^2*renBSGBallNum δ R
  calc
    _ ≤ (renBSGBallNum δ Z':ℝ)*(3:ℝ)^d := hZ
    _ ≤ (D*renBSGBallNum δ A)*(3:ℝ)^d := mul_le_mul_of_nonneg_right hZC (by positivity)
    _ ≤ (D*(D*renBSGBallNum δ R))*(3:ℝ)^d := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hAC hD) (by positivity)
    _ = _ := by ring

end RenGraphNetTube
end
end Falconer
