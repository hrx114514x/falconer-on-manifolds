import Falconer.RenWedgeAngularMean
import Mathlib.Analysis.InnerProductSpace.Projection

namespace Falconer
noncomputable section
open Classical Set Metric Submodule

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [CompleteSpace E]

/-- A contraction maps every affine rank-k plane band into another
rank-k plane band, extending the actual image subspace if needed. -/
theorem ren_contraction_plane_band
    (L : E→L[ℝ] E) (hL : ‖L‖≤1)
    (A : Submodule ℝ E) (k : ℕ) (hA : Module.finrank ℝ A=k) (hk : k≤Module.finrank ℝ E) :
    ∃ W : Submodule ℝ E, Module.finrank ℝ W=k ∧
      ∀ z : E,‖Wᗮ.orthogonalProjection (L z)‖≤‖Aᗮ.orthogonalProjection z‖ := by
  let V : Submodule ℝ E := A.map L.toLinearMap
  have hV : Module.finrank ℝ V≤k := (Submodule.finrank_map_le L.toLinearMap A).trans_eq hA
  obtain ⟨W,hVW,hW⟩ := renSpan_extend_rank V k hV hk
  refine ⟨W,hW,?_⟩
  intro z
  let a : E := A.orthogonalProjection z
  have haV : L a∈V := by
    change L.toLinearMap a∈A.map L.toLinearMap
    exact Submodule.mem_map.mpr ⟨a,(A.orthogonalProjection z).property,rfl⟩
  have ha : L a∈W := hVW haV
  have hzero : Wᗮ.orthogonalProjection (L a)=0 := Submodule.orthogonalProjection_mem_subspace_orthogonalComplement_eq_zero
    (W.le_orthogonal_orthogonal ha)
  have he : Wᗮ.orthogonalProjection (L (z-a))=Wᗮ.orthogonalProjection (L z) := by rw [map_sub,map_sub,hzero,sub_zero]
  rw [←he]
  calc
    _ ≤ ‖L (z-a)‖ := (Wᗮ.orthogonalProjection.le_opNorm _).trans
      (by simpa using mul_le_mul_of_nonneg_right Wᗮ.orthogonalProjection_norm_le (norm_nonneg (L (z-a))))
    _ ≤ ‖z-a‖ := (L.le_opNorm _).trans
      (by simpa using mul_le_mul_of_nonneg_right hL (norm_nonneg (z-a)))
    _ = _ := by
      change ‖z-(A.orthogonalProjection z:E)‖=_
      rw [←A.orthogonalProjection_orthogonal_val z,Submodule.norm_coe]

end
end Falconer
