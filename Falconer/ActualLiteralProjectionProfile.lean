import Falconer.ActualProjectionRegularCoordinateTransport
import Falconer.ActualBModelScalePacket
import Falconer.ActualLiteralCanonicalSupport
open Set MeasureTheory Metric
open scoped ENNReal
namespace Falconer
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable {d N:ℕ}

/-- The actual normalized original class anchor has the finite-scale
Frostman law dictated exactly by the centered suffix profile cost.
The class is not renamed or replaced by a chosen point measure. -/
theorem actualLiteral_projection_profile
    (b:OrthonormalBasis (Fin d) ℝ E) (o:E) (C:FrostmanCube d)
    (ρ:Measure E) [IsFiniteMeasure ρ] (m:ℕ→ℝ) (err:ℝ) (hN:0<N)
    {p t:ℕ} (hpt:p≤t) (ht:t≤N) (P:List (Fin d→Bool)) (hP:P.length=p)
    (hlow:ENNReal.ofReal (((2:ℝ)^N)^(-m p-err))≤ρ (suffixPhysicalCube b o (C.descend P)))
    (hup:∀ a≤N,∀ q:List (Fin d→Bool),q.length=a→
      ρ (suffixPhysicalCube b o (C.descend q))≤ENNReal.ofReal (((2:ℝ)^N)^(-m a+err))) :
    let R := (2:ℝ)^N
    let S := (d:ℝ)/2
    let A := actualDyadicCenteredProfile N d m
    let k := profileIntervalCost A p p t
    let Y := suffixPhysicalCube b o (C.descend P)
    let τ := originalProjectionNormalizedLaw ρ Y (suffixPhysicalCentre b o (C.descend P)) (C.descend P).side
    IsProbabilityMeasure τ ∧
      ∀ (x : E) (r : ℝ), ((2:ℝ)^(t-p))⁻¹ ≤ r → r ≤ 1 →
        τ (closedBall x r)≤ENNReal.ofReal (((7:ℝ)^d*2^S)*R^(k+2*err)*r^S) := by
  dsimp only
  let R := (2:ℝ)^N
  let S := (d:ℝ)/2
  let A := actualDyadicCenteredProfile N d m
  let k := profileIntervalCost A p p t
  let C₀ := C.descend P
  let Y := suffixPhysicalCube b o C₀
  let f := nearShellCoordinates b o
  let μ := ρ.map f
  let K := R^(k+2*err)
  have hR : 1≤R := one_le_pow₀ (by norm_num)
  have hRp : 0<R := by positivity
  have hNp : (N:ℝ)≠0 := by positivity
  have hS : 0≤S := by positivity
  have hf : Measurable f := by
    apply measurable_pi_lambda
    intro i
    exact (show Continuous (fun x:E=>b.repr (x-o) i) from by fun_prop).measurable
  have hmass (q:List (Fin d→Bool)) : μ (C.descend q).carrier=ρ (suffixPhysicalCube b o (C.descend q)) :=
    Measure.map_apply hf (C.descend q).carrier_measurable
  have hpos : ρ Y≠0 := ne_of_gt ((ENNReal.ofReal_pos.mpr (by positivity : 0<R^(-m p-err))).trans_le hlow)
  have hμpos : μ C₀.carrier≠0 := by rw [show C₀=C.descend P from rfl,hmass]; exact hpos
  have hbudget : ∀ q:List (Fin d→Bool),q.length≤t-p→
      μ (C₀.descend q).carrier≤ENNReal.ofReal (K*((2:ℝ)^q.length)⁻¹ ^ S)*μ C₀.carrier := by
    intro q hq
    have hlen : (P++q).length=p+q.length := by simp [hP]
    have hN' : p+q.length≤N := by omega
    have hcur := hup (p+q.length) hN' (P++q) hlen
    have hj : p+q.length≤t := by omega
    obtain ⟨u,hu,hmin⟩ := depthMinimumValue_spec A hpt
    have hcost : A p-A (p+q.length)≤k := by
      dsimp [k,profileIntervalCost]
      rw [hmin]
      linarith [hu.2.2 (p+q.length) (by omega) hj]
    have he : R^(m p-m (p+q.length)+2*err)≤K*((2:ℝ)^q.length)⁻¹ ^ S := by
      have hs : ((2:ℝ)^q.length)⁻¹ ^ S=R^(-S*((q.length:ℝ)/N)) := by
        rw [Real.inv_rpow (by positivity),←Real.rpow_natCast (2:ℝ) q.length,
          ←Real.rpow_mul (by norm_num : (0:ℝ)≤2),←Real.rpow_neg (by norm_num : (0:ℝ)≤2)]
        dsimp [R]
        rw [←Real.rpow_natCast (2:ℝ) N,←Real.rpow_mul (by norm_num : (0:ℝ)≤2)]
        congr 1
        field_simp
        ring
      rw [hs,show K=R^(k+2*err) from rfl,←Real.rpow_add hRp]
      apply Real.rpow_le_rpow_of_exponent_le hR
      unfold A actualDyadicCenteredProfile at hcost
      push_cast at hcost
      have hs' : (d:ℝ)/2*((p:ℝ)/N) - (d:ℝ)/2*(((p:ℝ)+q.length)/N)= -S*(q.length/N) := by dsimp [S]; ring
      linarith
    have he' : R^(-m (p+q.length)+err)≤K*((2:ℝ)^q.length)⁻¹ ^ S*R^(-m p-err) := by
      calc
        _ = R^(m p-m (p+q.length)+2*err)*R^(-m p-err) := by rw [←Real.rpow_add hRp]; congr 1; ring
        _ ≤ _ := mul_le_mul_of_nonneg_right he (by positivity)
    rw [show C₀=C.descend P from rfl,←FrostmanCube.descend_append,hmass,hmass]
    refine hcur.trans ((ENNReal.ofReal_le_ofReal he').trans ?_)
    rw [ENNReal.ofReal_mul (by positivity : 0≤K*((2:ℝ)^q.length)⁻¹ ^ S)]
    exact mul_le_mul_left' hlow _
  have H := FrostmanCube.conditionalLaw_rescaled_euclidean_exact μ C₀ (t-p) hS (by positivity : 0≤K)
    hμpos (measure_ne_top _ _) hbudget
  refine ⟨originalProjectionNormalizedLaw_probability ρ Y (suffixPhysicalCube_measurable b o C₀) _ _ hpos,?_⟩
  intro x r hr hru
  apply (projectionNormalized_coordinate_Frostman ρ b o C₀ ((2:ℝ)^(t-p))
    ((7:ℝ)^d*2^S*K) S ?_ x r hr hru)
  intro x' r' hr' hru'
  have hh := H.2.2 r' hr' hru' x'
  rw [Real.mul_rpow (by norm_num : (0:ℝ)≤2) (by have := inv_pos.mpr (show 0<(2:ℝ)^(t-p) by positivity); linarith)] at hh
  convert hh using 2 <;> ring
end
end Falconer
