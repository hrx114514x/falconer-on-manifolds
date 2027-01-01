import Falconer.RadialMiddleAngularPlate
import Falconer.RadialMiddleNumeric

/-! The coordinate source class changes only the label of the pin.
The target angular law remains the original probability restricted
to that exact fibre, hence both the cap budget and ambient
rank-k plate bands are inherited without a coordinate factor. -/
namespace Falconer
namespace FrostmanCube
noncomputable section
open Set Metric MeasureTheory
open scoped ENNReal ContDiff
variable {d : ℕ} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]
  [SecondCountableTopology E]

theorem PlateAmbientFamily.coordinate_bad_angular_band
    (C D : FrostmanCube d) (coord : E ≃L[ℝ] (Fin d → ℝ))
    (μ ν : Measure E) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (Log : E×E → E) (R : Set (E×E)) (k : ℕ) (omegaVal b : ℝ)
    (P : PlateAmbientFamily C D coord μ ν Log R k omegaVal b)
    (N : ℕ) (G : Set ((Fin d → ℝ)×E)) (hGm : MeasurableSet G)
    (hG : ∀ z p, (z,p) ∈ G → (coord.symm z,p) ∈ P.ΓN N)
    (O : Set (E×E)) (hO : IsOpen O) (hLog : ContDiffOn ℝ ∞ Log O)
    (hn : ∀ p ∈ O, Log p ≠ 0)
    (hGO : ∀ z p, (z,p) ∈ G → (coord.symm z,p) ∈ O) (z : Fin d → ℝ)
    (B : Set E) {a : ℝ≥0∞}
    (hm : a ≤ radialOriginalAngularLaw ν G
      (fun p => radialLogBorel Log O (coord.symm p.1,p.2)) z B)
    (H : Submodule ℝ E) (hH : Module.finrank ℝ H = k)
    (r : ℝ) (hr : plateScale N ≤ r) (hr1 : r≤1) :
    radialBadAngularLaw (radialOriginalAngularLaw ν G
      (fun p => radialLogBorel Log O (coord.symm p.1,p.2)) z) B
      {v | ‖Hᗮ.orthogonalProjection v‖ ≤ r} ≤
      a⁻¹ * ENNReal.ofReal (P.cap_const*r^(omegaVal*b)) := by
  let A : Set E := {v | ‖Hᗮ.orthogonalProjection v‖ ≤ r}
  have hA : MeasurableSet A := measurableSet_le
    (Hᗮ.orthogonalProjection.continuous.norm.measurable) measurable_const
  apply radialBadAngularLaw_test_le _ B A hm
  rw [radialLogAngularLaw_test_eq ν G hGm coord.symm coord.symm.continuous.measurable Log O hO hLog hn z
    (fun p hp => hGO z p hp) A hA]
  rw [Measure.restrict_apply' (hGm.preimage measurable_prodMk_left)]
  apply (measure_mono ?_).trans ((P.cap N r hr hr1).1 (coord.symm z) ⟨H,hH⟩)
  intro p hp
  exact ⟨hG z p hp.2,hp.1⟩

theorem radialMiddle_coordinate_point_law_numeric
    (C : FrostmanCube d) (coord : E ≃L[ℝ] (Fin d → ℝ))
    (μ : Measure (Fin d → ℝ)) [IsProbabilityMeasure μ] (hroot : μ C.carrier = 1)
    {lam : ℝ} (hlam : 0<lam) (N M : ℕ) (hN : 0<N) (hM : 0<M)
    (hgap : (d:ℝ)*(1/(M:ℝ)+1/(N:ℝ)) ≤ lam)
    (ref : List (Fin d → Bool))
    (href : ref ∈ C.radialRetainedLeaves μ (ENNReal.ofReal (((2:ℝ)^N)^(-lam))) N)
    (s t q err : ℝ) (ht : 0≤t) (j k : ℕ)
    (hv : C.radialFixedContactValid μ lam N ref s t q err j k)
    (parent : List (Fin d → Bool)) (hparent : parent.length = j)
    (x : Fin d → ℝ) (hxQ : x ∈ (C.descend parent).carrier)
    (hx : x ∈ C.radialFixedLabelClass μ lam N M ref)
    (hgood : x ∉ C.radialFixedLabelDensityBad μ lam N M)
    {t' η : ℝ} (v : E) (r : ℝ) (hr : radialMiddleDelta j k ≤ r) (hr1 : r≤1)
    (hbudget : let A := C.side/max 1 ‖coord.toContinuousLinearMap‖
      A*radialMiddleDelta j k ≤ max 1 A*r ∧
      (7:ℝ)^d*(radialMiddleR N)^(t/N+11*lam)*2^t*((max 1 A*r)/A)^t ≤
        (radialMiddleDelta j k)^(-η)*r^t') :
    let α := Measure.map (C.radialMiddleScale coord parent j)
      (radialActualParentLaw μ (C.radialFixedLabelClass μ lam N M ref) (C.descend parent).carrier)
    α (closedBall v r) ≤ ENNReal.ofReal ((radialMiddleDelta j k)^(-η)*r^t') := by
  let A := C.side/max 1 ‖coord.toContinuousLinearMap‖
  let α := Measure.map (C.radialMiddleScale coord parent j)
      (radialActualParentLaw μ (C.radialFixedLabelClass μ lam N M ref) (C.descend parent).carrier)
  have hpos : 0<r := (radialMiddle_numeric_delta (j:=j) hv.2.1).1.trans_le hr
  have hrr : r ≤ max 1 A*r := by nlinarith [le_max_left 1 A]
  change α (closedBall v r) ≤ _
  apply (measure_mono (closedBall_subset_closedBall hrr)).trans
  apply (C.radialMiddleScale_parent_allRadius coord μ hroot hlam N M hN hM hgap ref href
    s t q err ht j k hv parent hparent x hxQ hx hgood v (max 1 A*r) hbudget.1).trans
  exact ENNReal.ofReal_le_ofReal hbudget.2

end
end FrostmanCube
end Falconer
