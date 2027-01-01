import Falconer.ActualProjectionRegularCoordinateTransport

open Set MeasureTheory Metric
open scoped ENNReal NNReal
namespace Falconer
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {d N : ℕ}

def suffixCoordinateInverse (b : OrthonormalBasis (Fin d) ℝ E) (o : E)
    (u : Fin d→ℝ) : E :=
  o+b.repr.symm ((WithLp.equiv 2 (Fin d→ℝ)).symm u)

theorem suffixCoordinateInverse_measurable (b : OrthonormalBasis (Fin d) ℝ E) (o : E) :
    Measurable (suffixCoordinateInverse b o) := by
  let e : EuclideanSpace ℝ (Fin d) ≃ (Fin d→ℝ) := WithLp.equiv 2 _
  have ha : AntilipschitzWith _ e := PiLp.antilipschitzWith_equiv 2 _
  have he : Continuous e.symm := by
    apply LipschitzWith.continuous (K := ((Fintype.card (Fin d) : ℝ≥0) ^ (1 / (2:ℝ≥0∞)).toReal))
    intro x y
    simpa using ha (e.symm x) (e.symm y)
  exact (continuous_const.add (b.repr.symm.continuous.comp he)).measurable

theorem suffixCoordinateInverse_exact (b : OrthonormalBasis (Fin d) ℝ E) (o : E) :
    nearShellCoordinates b o ∘ suffixCoordinateInverse b o = id := by
  funext u i
  unfold nearShellCoordinates suffixCoordinateInverse
  change b.repr (o+b.repr.symm ((WithLp.equiv 2 (Fin d→ℝ)).symm u)-o) i=u i
  rw [add_sub_cancel_left,LinearIsometryEquiv.apply_symm_apply]
  rfl

/-- The actual physical regular class is the genuine chart transport
of the earlier original regular mesh class law. -/
def actualPhysicalRegularClassLaw (b : OrthonormalBasis (Fin d) ℝ E) (o : E)
    (C : FrostmanCube d) (μ : Measure (Fin d→ℝ))
    (s : Finset (FrostmanCube.GridLeaf d N)) (depth : ℕ→ℕ) (M J : ℕ)
    (ref : FrostmanCube.GridLeaf d N) : Measure E :=
  (C.actualRegularClassLaw μ s depth M J ref).map (suffixCoordinateInverse b o)

theorem actualPhysicalRegularClassLaw_coordinate (b : OrthonormalBasis (Fin d) ℝ E) (o : E)
    (C : FrostmanCube d) (μ : Measure (Fin d→ℝ))
    (s : Finset (FrostmanCube.GridLeaf d N)) (depth : ℕ→ℕ) (M J : ℕ)
    (ref : FrostmanCube.GridLeaf d N) :
    (actualPhysicalRegularClassLaw b o C μ s depth M J ref).map (nearShellCoordinates b o) =
      C.actualRegularClassLaw μ s depth M J ref := by
  unfold actualPhysicalRegularClassLaw
  have hf : Measurable (nearShellCoordinates b o) := by
    apply measurable_pi_lambda
    intro i
    exact (show Continuous (fun x : E => b.repr (x-o) i) from by fun_prop).measurable
  rw [Measure.map_map hf (suffixCoordinateInverse_measurable b o),suffixCoordinateInverse_exact,Measure.map_id]

/-- The actual normalized physical conditional projection measure of
each actual occupied class anchor has the same finite-scale Frostman
profile already proved for the original mesh coordinate law. -/
theorem actualPhysicalRegularClass_projection_ready
    (b : OrthonormalBasis (Fin d) ℝ E) (o : E)
    (C : FrostmanCube d) (μ : Measure (Fin d→ℝ)) [IsFiniteMeasure μ]
    (s : Finset (FrostmanCube.GridLeaf d N)) (depth : ℕ→ℕ) (M J : ℕ)
    (ref : FrostmanCube.GridLeaf d N)
    (h0 : depth 0=N) (hJ : depth J=0) (hJp : 0<J)
    (hdepth : ∀ j, depth (j+1)≤depth j)
    (hstrict : ∀ j<J, depth (j+1)<depth j)
    (hw : ∀ l∈s, ((2:ℝ)^M)⁻¹≤C.originalLeafWeight μ l ∧ C.originalLeafWeight μ l≤1)
    (href : ref∈s) (m : ℕ→ℝ) (e : ℝ)
    (hline : ∀ i<J, ∀ t : ℕ, depth (i+1)≤t → t≤depth i →
      m t=regularMeshLine (depth (i+1):ℝ) (depth i:ℝ)
        (regularMeshProfile (C.actualMeshBranchBin μ s depth M ref) J (i+1):ℝ)
        ((regularMeshProfile (C.actualMeshBranchBin μ s depth M ref) J i:ℝ)-
         (regularMeshProfile (C.actualMeshBranchBin μ s depth M ref) J (i+1):ℝ)) (t:ℝ))
    (herror : ∀ i<J, (J:ℝ)+1+(d:ℝ)*((depth i:ℝ)-(depth (i+1):ℝ))≤e)
    (p : List (Fin d→Bool)) (n : ℕ) (hpn : p.length+n≤N)
    (hpos : C.actualRegularClassLaw μ s depth M J ref (C.descend p).carrier≠0)
    {S Amin : ℝ} (hS : 0≤S)
    (hmin : ∀ j, j≤n → Amin ≤ m (p.length+j)-S*((p.length+j:ℕ):ℝ)) :
    let ρ := actualPhysicalRegularClassLaw b o C μ s depth M J ref
    let Y := suffixPhysicalCube b o (C.descend p)
    let τ := originalProjectionNormalizedLaw ρ Y (suffixPhysicalCentre b o (C.descend p)) (C.descend p).side
    IsProbabilityMeasure τ ∧ (∀ᵐ x ∂τ, ‖x‖≤Real.sqrt d) ∧
      (∀ x : E, ∀ r : ℝ, ((2:ℝ)^n)⁻¹≤r → r≤1 →
        τ (closedBall x r)≤ENNReal.ofReal (max 1 ((7:ℝ)^d*(2:ℝ)^(2*e)*
          (2:ℝ)^(m p.length-S*(p.length:ℝ)-Amin)*(2:ℝ)^S)*r^S)) := by
  dsimp only
  let ρ := actualPhysicalRegularClassLaw b o C μ s depth M J ref
  let Y := suffixPhysicalCube b o (C.descend p)
  have hcoord := actualPhysicalRegularClassLaw_coordinate b o C μ s depth M J ref
  have hf : Measurable (nearShellCoordinates b o) := by
    apply measurable_pi_lambda
    intro i
    exact (show Continuous (fun x : E => b.repr (x-o) i) from by fun_prop).measurable
  have hmass : ρ Y=C.actualRegularClassLaw μ s depth M J ref (C.descend p).carrier := by
    rw [← hcoord,Measure.map_apply hf (C.descend p).carrier_measurable]
    rfl
  have hY := suffixPhysicalCube_measurable b o (C.descend p)
  letI : IsFiniteMeasure ρ := by dsimp [ρ,actualPhysicalRegularClassLaw,FrostmanCube.actualRegularClassLaw]; infer_instance
  refine ⟨originalProjectionNormalizedLaw_probability ρ Y hY _ _ (hmass.symm ▸ hpos),
    originalProjectionNormalized_support_cube b o (C.descend p) ρ,?_⟩
  obtain ⟨_,_,H⟩ := C.actualClass_profile_projection_ready μ s depth M J ref
    h0 hJ hJp hdepth hstrict hw href m e hline herror p n hpn hpos hS hmin
  apply projectionNormalized_coordinate_Frostman ρ b o (C.descend p) ((2:ℝ)^n) _ S
  intro x r hr hru
  rw [hcoord]
  exact H r hr hru x

end
end Falconer
