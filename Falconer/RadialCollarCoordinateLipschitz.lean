import Falconer.RadialGenuinePreparedCollar

namespace Falconer
namespace FrostmanCube
noncomputable section
open Set MeasureTheory Metric
open scoped ENNReal
variable {d : ℕ} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]
  [SecondCountableTopology E]

theorem radialCoordinate_lipschitz_from_box
    (C : FrostmanCube d) (coord : E ≃L[ℝ] (Fin d → ℝ))
    (Log : E×E→E) (O : Set (E×E)) (P Z : Set E)
    (hC : ∀ x∈C.carrier, coord.symm x∈Z)
    {L : ℝ} (hL : 0≤L)
    (hLip : ∀ p : E, ∀ z∈Z, ∀ z'∈Z,
      dist (radialLogBoxBorel Log O P (p,z)) (radialLogBoxBorel Log O P (p,z')) ≤ L*dist z z') :
    ∀ p : E, ∀ z∈C.carrier, ∀ z'∈C.carrier,
      dist (radialLogBoxBorel Log O P (p,coord.symm z))
        (radialLogBoxBorel Log O P (p,coord.symm z')) ≤
          (L*‖coord.symm.toContinuousLinearMap‖)*dist z z' := by
  intro p z hz z' hz'
  calc
    _ ≤ L*dist (coord.symm z) (coord.symm z') := hLip p _ (hC z hz) _ (hC z' hz')
    _ ≤ _ := by
      rw [mul_assoc]
      apply mul_le_mul_of_nonneg_left _ hL
      rw [dist_eq_norm,dist_eq_norm,← map_sub]
      exact ContinuousLinearMap.le_opNorm coord.symm.toContinuousLinearMap _

end
end FrostmanCube
end Falconer
