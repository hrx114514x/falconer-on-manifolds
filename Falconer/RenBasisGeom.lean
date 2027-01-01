import Falconer.RenFrameEnvelope
import Falconer.RenKakeyaPairVolume
import Falconer.RenKakeyaFrame

/-! Actual fixed-basis wedge and cross-section determinant cancellation. -/
namespace Falconer
noncomputable section
open Set MeasureTheory Metric
open scoped ENNReal BigOperators RealInnerProductSpace
open Classical Matrix
set_option maxHeartbeats 2000000

variable {d : ℕ}

def renBasisMatrix (w : Fin d → RenKakeyaSpace d) : Matrix (Fin d) (Fin d) ℝ :=
  fun j i => w i j

theorem renBasisMatrix_gram (w : Fin d → RenKakeyaSpace d) :
    renGram w = (renBasisMatrix w)ᵀ * renBasisMatrix w := by
  ext i j
  simp only [renGram,Matrix.mul_apply,Matrix.transpose_apply,renBasisMatrix,EuclideanSpace.inner_eq_star_dotProduct,star_trivial, dotProduct]
  exact Finset.sum_congr rfl fun k _ => mul_comm _ _

theorem renBasisWedge_det (w : Fin d → RenKakeyaSpace d) :
    renKakeyaWedge w = ENNReal.ofReal |(renBasisMatrix w).det| := by
  rw [renKakeyaWedge_eq_gram,renBasisMatrix_gram,Matrix.det_mul,Matrix.det_transpose,← pow_two,Real.sqrt_sq_eq_abs]

def renBasisMap (w : Fin d → RenKakeyaSpace d) (y : Fin d → ℝ) : RenKakeyaSpace d :=
  ∑ i, y i • w i

theorem renBasisMap_coord (w : Fin d → RenKakeyaSpace d) (y : Fin d → ℝ) :
    EuclideanSpace.measurableEquiv (Fin d) (renBasisMap w y) = (renBasisMatrix w).mulVec y := by
  funext j
  change (∑ i, y i • w i) j = _
  change (EuclideanSpace.projₗ j) (∑ i, y i • w i) = _
  rw [map_sum]
  simp only [map_smul,smul_eq_mul,Matrix.mulVec,dotProduct,renBasisMatrix]
  exact Finset.sum_congr rfl fun k _ => mul_comm _ _

theorem renBasisMap_measurable (w : Fin d → RenKakeyaSpace d) :
    Measurable (renBasisMap w) := by
  unfold renBasisMap
  exact Finset.measurable_sum _ fun i _ => (measurable_pi_apply i).smul measurable_const

theorem renBasisMap_volume (w : Fin d → RenKakeyaSpace d)
    (hw : (renBasisMatrix w).det ≠ 0) :
    Measure.map (renBasisMap w) volume = ENNReal.ofReal |(renBasisMatrix w).det⁻¹| • volume := by
  let e := EuclideanSpace.measurableEquiv (Fin d)
  have he := EuclideanSpace.volume_preserving_measurableEquiv (Fin d)
  have hf : renBasisMap w = e.symm ∘ Matrix.toLin' (renBasisMatrix w) := by
    funext y
    apply e.injective
    simp only [Function.comp_apply,MeasurableEquiv.apply_symm_apply]
    exact renBasisMap_coord w y
  rw [hf,← Measure.map_map e.symm.measurable (Matrix.toLin' (renBasisMatrix w)).continuous_on_pi.measurable,
    Real.map_matrix_volume_pi_eq_smul_volume_pi hw,Measure.map_smul,(he.symm e).map_eq]

theorem renBasisMap_insert {n : ℕ} (w : Fin (n+1) → RenKakeyaSpace (n+1))
    (i : Fin (n+1)) (s : ℝ) (z : Fin n → ℝ) :
    renBasisMap w (i.insertNth s z) = renBasisMap w (i.insertNth 0 z) + s • w i := by
  unfold renBasisMap
  conv_lhs => rw [i.sum_univ_succAbove]
  conv_rhs => congr; rw [i.sum_univ_succAbove]
  simp only [Fin.insertNth_apply_same,Fin.insertNth_apply_succAbove,zero_smul,zero_add]
  exact add_comm _ _

theorem renBasisTube_insert {n : ℕ} (w : Fin (n+1) → RenKakeyaSpace (n+1))
    (i : Fin (n+1)) (s : ℝ) (z : Fin n → ℝ) (a : RenKakeyaSpace (n+1))
    (hw : ‖w i‖ = 1) :
    renBasisMap w (i.insertNth s z) ∈ renAnchorTube (w i) a 1 ↔
      renBasisMap w (i.insertNth 0 z) ∈ renAnchorTube (w i) a 1 := by
  rw [renBasisMap_insert]
  have hinner : ⟪w i,w i⟫ = 1 := by rw [real_inner_self_eq_norm_sq,hw]; norm_num
  have hp (v : RenKakeyaSpace (n+1)) : renPerpendicular (w i) (v+s • w i-a) = renPerpendicular (w i) (v-a) := by
    rw [show v+s • w i-a = (v-a)+s • w i by abel]
    simp only [renPerpendicular,inner_add_left,real_inner_smul_left,hinner,mul_one,add_smul]
    abel
  unfold renAnchorTube
  simp only [Set.mem_setOf_eq,hp]

end
end Falconer
