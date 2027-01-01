import Falconer.RadialActualContactChoices
import Falconer.RadialMiddleAngularInputs

/-! The normalized parent law is a probability whenever its original
class/parent mass is positive; its compact Hilbert support and
Frostman ball estimate refer to precisely the same restriction. -/
namespace Falconer
namespace FrostmanCube
noncomputable section
open Set Metric MeasureTheory
open scoped ENNReal
variable {d : ℕ} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]
  [SecondCountableTopology E]

theorem radialMiddleScale_parent_probability
    (C : FrostmanCube d) (coord : E ≃L[ℝ] (Fin d → ℝ))
    (μ : Measure (Fin d → ℝ)) [IsFiniteMeasure μ] (Q : Set (Fin d → ℝ))
    (parent : List (Fin d → Bool)) (j : ℕ)
    (hm : (μ.restrict Q) (C.descend parent).carrier ≠ 0) :
    IsProbabilityMeasure (Measure.map (C.radialMiddleScale coord parent j)
      (radialActualParentLaw μ Q (C.descend parent).carrier)) := by
  haveI := radialActualParentLaw_prob μ Q (C.descend parent).carrier hm
  exact isProbabilityMeasure_map (C.radialMiddleScale_measurable coord parent j).aemeasurable

theorem radialMiddleScale_parent_support
    (C : FrostmanCube d) (coord : E ≃L[ℝ] (Fin d → ℝ))
    (μ : Measure (Fin d → ℝ)) [IsFiniteMeasure μ] (Q : Set (Fin d → ℝ)) (hQ : MeasurableSet Q)
    (parent : List (Fin d → Bool)) (N j : ℕ) (hN : 0<N) (hparent : parent.length = j) :
    (Measure.map (C.radialMiddleScale coord parent j)
      (radialActualParentLaw μ Q (C.descend parent).carrier))
      (closedBall (0:E) (‖coord.symm.toContinuousLinearMap‖*C.side))ᶜ = 0 := by
  let V := (C.descend parent).carrier
  let D := ‖coord.symm.toContinuousLinearMap‖*C.side
  let scale := C.radialMiddleScale coord parent j
  have hV : MeasurableSet V := (C.descend parent).carrier_measurable
  have hsub : V ⊆ scale ⁻¹' closedBall 0 D := by
    intro z hz
    rw [mem_preimage,mem_closedBall,dist_zero_right]
    have hh := C.radial_cube_scaled_support coord parent N j hN hparent z hz
    simpa [scale, D, radialMiddleScale, radial_dyadic_contact_scale N j hN] using hh
  have hzero : radialActualParentLaw μ Q V Vᶜ = 0 := by
    rw [radialActualParentLaw_apply μ Q V hV]
    rw [inter_compl_self,measure_empty,ENNReal.zero_div]
  rw [Measure.map_apply (C.radialMiddleScale_measurable coord parent j) isClosed_closedBall.measurableSet.compl]
  exact le_antisymm ((measure_mono (show scale ⁻¹' (closedBall 0 D)ᶜ ⊆ Vᶜ from
    fun z hz hzV => hz (hsub hzV))).trans_eq hzero) (zero_le _)

end
end FrostmanCube
end Falconer
