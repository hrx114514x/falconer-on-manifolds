import Falconer.RadialMiddleAngularLog
import Falconer.PlateAmbientFamily
import Falconer.RenDyadicNets

/-! The normalized bad angular law also inherits the actual ambient
plate band tests on the same original relation. This is not a new
angular distribution with independently assumed nonconcentration. -/
namespace Falconer
namespace FrostmanCube
noncomputable section
open Set MeasureTheory Metric
open scoped ENNReal ContDiff
variable {d : ℕ} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]
  [SecondCountableTopology E]

theorem PlateAmbientFamily.bad_angular_band
    (C D : FrostmanCube d) (coord : E ≃L[ℝ] (Fin d → ℝ))
    (μ ν : Measure E) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (Log : E×E → E) (R : Set (E×E)) (k : ℕ) (omegaVal b : ℝ)
    (P : PlateAmbientFamily C D coord μ ν Log R k omegaVal b)
    (N : ℕ) (G : Set (E×E)) (hGm : MeasurableSet G) (hG : G ⊆ P.ΓN N)
    (O : Set (E×E)) (hO : IsOpen O) (hLog : ContDiffOn ℝ ∞ Log O)
    (hn : ∀ p ∈ O, Log p ≠ 0)
    (hGO : G ⊆ O) (z : E) (B : Set E) {a : ℝ≥0∞}
    (hm : a ≤ radialOriginalAngularLaw ν G (radialLogBorel Log O) z B)
    (H : Submodule ℝ E) (hH : Module.finrank ℝ H = k)
    (r : ℝ) (hr : plateScale N ≤ r) (hr1 : r≤1) :
    radialBadAngularLaw (radialOriginalAngularLaw ν G (radialLogBorel Log O) z) B
      {v | ‖Hᗮ.orthogonalProjection v‖ ≤ r} ≤
      a⁻¹ * ENNReal.ofReal (P.cap_const*r^(omegaVal*b)) := by
  let A : Set E := {v | ‖Hᗮ.orthogonalProjection v‖ ≤ r}
  have hA : MeasurableSet A := measurableSet_le
    (Hᗮ.orthogonalProjection.continuous.norm.measurable) measurable_const
  apply radialBadAngularLaw_test_le _ B A hm
  rw [show radialOriginalAngularLaw ν G (radialLogBorel Log O) z A =
      radialOriginalAngularLaw ν G (fun p : E×E => radialLogBorel Log O (id p.1,p.2)) z A from rfl]
  rw [radialLogAngularLaw_test_eq ν G hGm id measurable_id Log O hO hLog hn z
    (fun p hp => hGO hp) A hA]
  rw [Measure.restrict_apply' (hGm.preimage measurable_prodMk_left)]
  apply (measure_mono ?_).trans ((P.cap N r hr hr1).1 z ⟨H,hH⟩)
  intro p hp
  exact ⟨hG hp.2,hp.1⟩

end
end FrostmanCube
end Falconer
