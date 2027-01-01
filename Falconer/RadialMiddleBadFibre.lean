import Falconer.RadialMiddleParentSupport
import Falconer.PlateAmbientCoordinateEndpoint

/-! One genuine selected middle-parent fibre. If the deep straight
tube conclusion rules out a normalized actual bad angular law with
the two original nonconcentration profiles, the original bad mass
is small. This is the precise remaining projection-theorem input. -/
namespace Falconer
namespace FrostmanCube
noncomputable section
open Set Metric MeasureTheory
open scoped ENNReal ContDiff
variable {d : ℕ} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]
  [SecondCountableTopology E]

theorem PlateAmbientFamily.coordinate_middle_bad_fibre
    (C D : FrostmanCube d) (coord : E ≃L[ℝ] (Fin d → ℝ))
    (μ ν : Measure E) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hroot : (μ.map coord) C.carrier=1)
    (Log : E×E → E) (R : Set (E×E)) (m : ℕ) (omegaVal b : ℝ)
    (P : PlateAmbientFamily C D coord μ ν Log R m omegaVal b)
    {lam : ℝ} (hlam : 0<lam) (N M : ℕ) (hN : 0<N) (hM : 0<M)
    (hgap : (d:ℝ)*(1/(M:ℝ)+1/(N:ℝ))≤lam)
    (ref : List (Fin d → Bool))
    (href : ref ∈ C.radialRetainedLeaves (μ.map coord) (ENNReal.ofReal (((2:ℝ)^N)^(-lam))) N)
    (s t q err : ℝ) (ht : 0≤t) (j k : ℕ)
    (hv : C.radialFixedContactValid (μ.map coord) lam N ref s t q err j k)
    (parent : List (Fin d → Bool)) (hparent : parent.length=j)
    (G : Set ((Fin d → ℝ)×E)) (hGm : MeasurableSet G)
    (hG : ∀ z p, (z,p) ∈ G → (coord.symm z,p) ∈ P.ΓN N)
    (htrim : G ⊆ Prod.fst ⁻¹' (C.radialFixedLabelDensityBad (μ.map coord) lam N M)ᶜ)
    (O : Set (E×E)) (hO : IsOpen O) (hLog : ContDiffOn ℝ ∞ Log O)
    (hn : ∀ p ∈ O, Log p ≠ 0)
    (hGO : ∀ z p, (z,p) ∈ G → (coord.symm z,p) ∈ O)
    {β ε η h t' : ℝ} (hβ : β≤η*h/4) (hh : 0≤h) (hη : 0≤η)
    (hrelgap : h≤((k-j:ℕ):ℝ)/N)
    (hC : P.cap_const≤(radialMiddleR N)^(η*h/4))
    (hcapbudget : (radialMiddleR N)^(ε+β)≤(radialMiddleDelta j k)^(-η))
    (hcap : ∀ z v r, radialMiddleDelta j k ≤ r → r≤1 →
      (ν.restrict (Prod.mk z ⁻¹' G)) {p | radialLogDirection Log (coord.symm z) p ∈ closedBall v r} ≤
        ENNReal.ofReal ((radialMiddleR N)^ε*r^q))
    (hpointbudget : ∀ r, radialMiddleDelta j k ≤ r → r≤1 →
      let A := C.side/max 1 ‖coord.toContinuousLinearMap‖
      A*radialMiddleDelta j k ≤ max 1 A*r ∧
      (7:ℝ)^d*(radialMiddleR N)^(t/N+11*lam)*2^t*((max 1 A*r)/A)^t ≤
        (radialMiddleDelta j k)^(-η)*r^t')
    (grid : Finset E) (n : ℕ) (width : ℝ) (mass : ℝ≥0∞) :
    letI : IsProbabilityMeasure (μ.map coord) := isProbabilityMeasure_map coord.continuous.measurable.aemeasurable
    let Q := C.radialFixedLabelClass (μ.map coord) lam N M ref
    let α := Measure.map (C.radialMiddleScale coord parent j)
      (radialActualParentLaw (μ.map coord) Q (C.descend parent).carrier)
    let Bad := renBadDirections α grid n width mass
    (IsProbabilityMeasure α →
      α (closedBall (0:E) (‖coord.symm.toContinuousLinearMap‖*C.side))ᶜ = 0 →
      (∀ v r, radialMiddleDelta j k ≤ r → r≤1 →
        α (closedBall v r) ≤ ENNReal.ofReal ((radialMiddleDelta j k)^(-η)*r^t')) →
      ∀ σ : Measure E, IsProbabilityMeasure σ →
      σ (Bad∩sphere (0:E) 1)ᶜ=0 →
      (∀ v r, radialMiddleDelta j k ≤ r → r≤1 →
        σ (closedBall v r) ≤ ENNReal.ofReal ((radialMiddleDelta j k)^(-η)*r^q)) →
      (∀ H : Submodule ℝ E, Module.finrank ℝ H=m → ∀ r,
        radialMiddleDelta j k ≤ r → r≤1 →
        σ {v | ‖Hᗮ.orthogonalProjection v‖ ≤ r} ≤
          ENNReal.ofReal ((radialMiddleDelta j k)^(-η)*r^(omegaVal*b))) → False) →
    ∀ᵐ z ∂(μ.map coord).restrict (Q∩(C.descend parent).carrier),
      (ν.restrict (Prod.mk z ⁻¹' G)) {p | radialLogBorel Log O (coord.symm z,p) ∈ Bad} ≤
        ENNReal.ofReal ((radialMiddleR N)^(-β)) := by
  classical
  haveI : IsProbabilityMeasure (μ.map coord) := isProbabilityMeasure_map coord.continuous.measurable.aemeasurable
  dsimp only
  let Q := C.radialFixedLabelClass (μ.map coord) lam N M ref
  let V := (C.descend parent).carrier
  let α := Measure.map (C.radialMiddleScale coord parent j)
      (radialActualParentLaw (μ.map coord) Q V)
  let Bad := renBadDirections α grid n width mass
  intro hno
  have hQ : MeasurableSet Q := by
    unfold Q radialFixedLabelClass
    dsimp only
    exact C.radialOriginalClass_measurable _ _ _ _ _ _
  have hV : MeasurableSet V := (C.descend parent).carrier_measurable
  by_cases hzero : ((μ.map coord).restrict Q) V=0
  · have he : (μ.map coord).restrict (Q∩V)=0 := by
      apply Measure.restrict_eq_zero.mpr
      rw [Measure.restrict_apply' hQ,inter_comm] at hzero
      exact hzero
    change ∀ᵐ z ∂(μ.map coord).restrict (Q∩V), _
    rw [he]
    simp
  · have hα := C.radialMiddleScale_parent_probability coord (μ.map coord) Q parent j hzero
    have hsup := C.radialMiddleScale_parent_support coord (μ.map coord) Q hQ parent N j hN hparent
    have hBad : MeasurableSet Bad := renBadDirections_measurable _ _ _ _ _
    filter_upwards [ae_restrict_mem (hQ.inter hV)] with z hz
    by_contra! hzbad
    let ang := radialOriginalAngularLaw ν G
      (fun p => radialLogBorel Log O (coord.symm p.1,p.2)) z
    have hrev : Measurable (fun p : (Fin d → ℝ)×E => radialLogBorel Log O (coord.symm p.1,p.2)) :=
      (radialLogBorel_measurable Log O hO hLog hn).comp
        ((coord.symm.continuous.measurable.comp measurable_fst).prodMk measurable_snd)
    have hm : ENNReal.ofReal ((radialMiddleR N)^(-β)) ≤ ang Bad := by
      rw [show ang = radialOriginalAngularLaw ν G _ z from rfl,
        radialOriginalAngularLaw_apply ν G _ hrev z Bad hBad]
      exact hzbad.le
    have hzgood : z ∉ C.radialFixedLabelDensityBad (μ.map coord) lam N M := by
      intro hb
      have hfibre : Prod.mk z ⁻¹' G = ∅ := by
        ext p
        simp only [mem_preimage,mem_empty_iff_false,iff_false]
        intro hp
        exact htrim hp hb
      have he : ν.restrict (Prod.mk z ⁻¹' G)=0 := by rw [hfibre,Measure.restrict_empty]
      rw [he] at hzbad
      exact (not_lt_of_ge (zero_le _)) hzbad
    have hpoint : ∀ v r, radialMiddleDelta j k ≤ r → r≤1 →
        α (closedBall v r) ≤ ENNReal.ofReal ((radialMiddleDelta j k)^(-η)*r^t') := by
      intro v r hr hr1
      exact C.radialMiddle_coordinate_point_law_numeric coord (μ.map coord) hroot hlam N M hN hM
        hgap ref href s t q err ht j k hv parent hparent z hz.2 hz.1 hzgood v r hr hr1
        (hpointbudget r hr hr1)
    obtain ⟨hσ,hsupp,hσcap,hσplane⟩ := P.coordinate_bad_angular_inputs C D coord μ ν Log R m omegaVal b
      N j k hN hv.2.1 G hGm hG O hO hLog hn hGO z Bad hBad hβ hh hη hrelgap hC hcapbudget
      (hcap z) hm
    exact hno hα hsup hpoint _ hσ hsupp hσcap hσplane

end
end FrostmanCube
end Falconer
