import Falconer.ActualProjectionOriginalMarkov
import Falconer.RegularProjectionClassLaw

open Set MeasureTheory Metric
open scoped ENNReal NNReal
namespace Falconer
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {d : ℕ}

/-- Physical normalization at the actual midpoint differs from the
coordinate normalization at the lower corner by one fixed isometry. -/
def projectionCoordinateMidpoint (b : OrthonormalBasis (Fin d) ℝ E)
    (v : EuclideanSpace ℝ (Fin d)) : E :=
  b.repr.symm (v-(WithLp.equiv 2 (Fin d→ℝ)).symm (fun _ => (1/2:ℝ)))

theorem projectionCoordinateMidpoint_isometry (b : OrthonormalBasis (Fin d) ℝ E) :
    Isometry (projectionCoordinateMidpoint b) := by
  apply Isometry.of_dist_eq
  intro x y
  unfold projectionCoordinateMidpoint
  rw [b.repr.symm.isometry.dist_eq,dist_sub_right]

/-- The exact original physical normalized full-anchor law is just
the regular mesh's normalized coordinate law transported by that
isometry, not a newly chosen class distribution. -/
theorem projectionNormalized_coordinate_exact
    (ρ : Measure E) [IsFiniteMeasure ρ] (b : OrthonormalBasis (Fin d) ℝ E)
    (o : E) (C : FrostmanCube d) :
    originalProjectionNormalizedLaw ρ (suffixPhysicalCube b o C)
      (suffixPhysicalCentre b o C) C.side =
    (FrostmanCube.actualNormalizedCoordinateLaw (ρ.map (nearShellCoordinates b o)) C).map
      (projectionCoordinateMidpoint b) := by
  let f := nearShellCoordinates b o
  have hf : Measurable f := by
    apply measurable_pi_lambda
    intro i
    exact (show Continuous (fun x:E => b.repr (x-o) i) from by fun_prop).measurable
  let g := fun x : Fin d→ℝ => (WithLp.equiv 2 (Fin d→ℝ)).symm (C.side⁻¹ • (x-C.origin))
  have hg : Measurable g := by
    let e : EuclideanSpace ℝ (Fin d) ≃ (Fin d→ℝ) := WithLp.equiv 2 _
    have ha : AntilipschitzWith _ e := PiLp.antilipschitzWith_equiv 2 _
    have he : Continuous e.symm := by
      apply LipschitzWith.continuous (K := ((Fintype.card (Fin d) : ℝ≥0) ^ (1 / (2:ℝ≥0∞)).toReal))
      intro x y
      simpa using ha (e.symm x) (e.symm y)
    exact he.measurable.comp (continuous_const.smul (continuous_id.sub continuous_const)).measurable
  have hG := (projectionCoordinateMidpoint_isometry b).continuous.measurable
  have hcarrier : MeasurableSet C.carrier := C.carrier_measurable
  have hmass : (ρ.map f) C.carrier=ρ (suffixPhysicalCube b o C) := Measure.map_apply hf hcarrier
  have hrestrict : (ρ.map f).restrict C.carrier=(ρ.restrict (suffixPhysicalCube b o C)).map f := by
    ext A hA
    rw [Measure.restrict_apply hA,Measure.map_apply hf (hA.inter hcarrier),
      Measure.map_apply hf hA,Measure.restrict_apply (hf hA),Set.preimage_inter]
    rfl
  have heq : ((projectionCoordinateMidpoint b ∘ g) ∘ f) =
      (fun x:E => C.side⁻¹ • (x-suffixPhysicalCentre b o C)) := by
    funext x
    apply b.repr.injective
    ext i
    change b.repr (projectionCoordinateMidpoint b (g (f x))) i =
      b.repr (C.side⁻¹ • (x-suffixPhysicalCentre b o C)) i
    rw [projectionCoordinateMidpoint,LinearIsometryEquiv.apply_symm_apply]
    have H := suffixPhysicalCentre_coord b o C i
    change b.repr (suffixPhysicalCentre b o C-o) i=C.origin i+C.side/2 at H
    have he : b.repr (x-suffixPhysicalCentre b o C) i =
      b.repr (x-o) i-b.repr (suffixPhysicalCentre b o C-o) i := by
      simp [map_sub]
    rw [map_smul]
    change (C.side⁻¹*(b.repr (x-o) i-C.origin i))-1/2 =
      C.side⁻¹*b.repr (x-suffixPhysicalCentre b o C) i
    rw [he,H]
    field_simp [C.pos.ne']
    <;> ring
  unfold originalProjectionNormalizedLaw FrostmanCube.actualNormalizedCoordinateLaw FrostmanCube.conditionalLaw
  change (ρ (suffixPhysicalCube b o C))⁻¹ •
    ((ρ.restrict (suffixPhysicalCube b o C)).map (fun x => C.side⁻¹ • (x-suffixPhysicalCentre b o C))) =
    ((((ρ.map f) C.carrier)⁻¹ • ((ρ.map f).restrict C.carrier)).map g).map (projectionCoordinateMidpoint b)
  rw [hmass,hrestrict,Measure.map_smul,Measure.map_smul,Measure.map_map hG hg,
    Measure.map_map (hG.comp hg) hf,heq]

/-- Original finite-scale Frostman profile transfers without additional
loss under the exact midpoint isometry. -/
theorem projectionNormalized_coordinate_Frostman
    (ρ : Measure E) [IsFiniteMeasure ρ] (b : OrthonormalBasis (Fin d) ℝ E)
    (o : E) (C : FrostmanCube d) (H K S : ℝ)
    (hprofile : ∀ x : EuclideanSpace ℝ (Fin d), ∀ r : ℝ, H⁻¹≤r → r≤1 →
      FrostmanCube.actualNormalizedCoordinateLaw (ρ.map (nearShellCoordinates b o)) C
        (closedBall x r)≤ENNReal.ofReal (K*r^S)) :
    ∀ x : E, ∀ r : ℝ, H⁻¹≤r → r≤1 →
      originalProjectionNormalizedLaw ρ (suffixPhysicalCube b o C)
        (suffixPhysicalCentre b o C) C.side (closedBall x r)≤ENNReal.ofReal (K*r^S) := by
  intro x r hr hru
  let e := projectionCoordinateMidpoint b
  let a : EuclideanSpace ℝ (Fin d) := b.repr x+(WithLp.equiv 2 (Fin d→ℝ)).symm (fun _ => (1/2:ℝ))
  have ha : e a=x := by
    dsimp [e,a,projectionCoordinateMidpoint]
    rw [add_sub_cancel_right,LinearIsometryEquiv.symm_apply_apply]
  have he : e ⁻¹' closedBall x r=closedBall a r := by
    ext y
    change dist (e y) x≤r ↔ dist y a≤r
    rw [← ha,(projectionCoordinateMidpoint_isometry b).dist_eq]
  rw [projectionNormalized_coordinate_exact ρ b o C,
    Measure.map_apply (projectionCoordinateMidpoint_isometry b).continuous.measurable isClosed_closedBall.measurableSet]
  change FrostmanCube.actualNormalizedCoordinateLaw (ρ.map (nearShellCoordinates b o)) C
    (e ⁻¹' closedBall x r)≤_
  rw [he]
  exact hprofile a r hr hru
end
end Falconer
