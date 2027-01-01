import Falconer.PlateProjectionFormula
import Falconer.PlateProjectionBorel

/-! The Borel label uses exactly the orthogonal projection onto the kernel
of the normal derivative, under the actual nonsingularity condition. -/
namespace Falconer
namespace PlateProjectionBorel

open Matrix Set
open scoped Matrix.L2OpNorm
noncomputable section
variable {d : Type*} [Fintype d] [DecidableEq d]

theorem normalDerivative_eq_plateProjB (P A : Mat d) :
    normalDerivative P A = plateProjB P A := rfl

theorem normalGram_eq_plateProjS (P A : Mat d) :
    normalGram P A = plateProjS P A := by
  simp [normalGram, normalDerivative, plateProjS, plateProjB, Matrix.star_eq_conjTranspose]

theorem tangentLabel_eq_plateProjT (P A : Mat d) :
    tangentLabel P A = plateProjT P A ((plateProjS P A)⁻¹) := by
  rw [← normalGram_eq_plateProjS]
  simp [tangentLabel, normalDerivative, plateProjT, plateProjB, Matrix.star_eq_conjTranspose]

theorem normalGram_det_ne_zero (P A : Mat d) (hp : P*P=P)
    (hs : Pᵀ=P) (ha : A.det ≠ 0) : (normalGram P A).det ≠ 0 := by
  rw [normalGram_eq_plateProjS]
  exact plateProj_matrix_normalGram_nonsingular P A hp hs ha

theorem tangentLabel_actual_projection (P A : Mat d) (hp : P*P=P)
    (hs : Pᵀ=P) (ha : A.det ≠ 0) (v : EuclideanSpace ℝ d) :
    plateMatrixCLM (tangentLabel P A) v =
      ((LinearMap.ker (plateMatrixCLM (normalDerivative P A)).toLinearMap).orthogonalProjection v :
        EuclideanSpace ℝ d) := by
  rw [tangentLabel_eq_plateProjT, normalDerivative_eq_plateProjB]
  exact plateProj_matrix_kernel_projection P A hp hs ha v

theorem tangentLabel_gap_eq_operator_gap (P A P' A' : Mat d) :
    ‖tangentLabel P A - tangentLabel P' A'‖ =
      ‖plateMatrixCLM (tangentLabel P A) - plateMatrixCLM (tangentLabel P' A')‖ := by
  rw [← map_sub]
  rfl

end
end PlateProjectionBorel
end Falconer
