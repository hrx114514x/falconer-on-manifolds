import Falconer.RadialMiddleParentBox
import Falconer.RadialActualMeshAssembly

/-! Actual scaled law of the original retained-label middle parent.
The radius conversion is by the fixed coordinate operator norm; no
new probability law is silently substituted. -/
namespace Falconer
namespace FrostmanCube
noncomputable section
open Set Metric MeasureTheory
open scoped ENNReal
variable {d : ℕ} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]
  [SecondCountableTopology E]

def radialMiddleScale (C : FrostmanCube d) (coord : E ≃L[ℝ] (Fin d → ℝ))
    (p : List (Fin d → Bool)) (j : ℕ) (z : Fin d → ℝ) : E :=
  (2:ℝ)^j • (coord.symm z-coord.symm (C.descend p).origin)

theorem radialMiddleScale_measurable (C : FrostmanCube d) (coord : E ≃L[ℝ] (Fin d → ℝ))
    (p : List (Fin d → Bool)) (j : ℕ) :
    Measurable (C.radialMiddleScale coord p j) := by
  unfold radialMiddleScale
  fun_prop

theorem radialMiddleScale_preimage_ball (C : FrostmanCube d) (coord : E ≃L[ℝ] (Fin d → ℝ))
    (p : List (Fin d → Bool)) (j u : ℕ) (hju : j≤u) (v : E) (r : ℝ)
    (hr : max 1 ‖coord.toContinuousLinearMap‖ * r ≤ C.side / (2:ℝ)^(u-j)) :
    (C.radialMiddleScale coord p j) ⁻¹' closedBall v r ⊆
      closedBall (coord (((2:ℝ)^j)⁻¹ • v + coord.symm (C.descend p).origin))
        (C.side/(2:ℝ)^u) := by
  intro z hz
  have hpow : 0 < (2:ℝ)^j := by positivity
  have hz' : ‖C.radialMiddleScale coord p j z-v‖ ≤ r := by
    simpa [mem_closedBall,dist_eq_norm] using hz
  have heq : z-coord (((2:ℝ)^j)⁻¹ • v+coord.symm (C.descend p).origin) =
      coord (((2:ℝ)^j)⁻¹ • (C.radialMiddleScale coord p j z-v)) := by
    nth_rw 1 [← coord.apply_symm_apply z]
    rw [← map_sub]
    congr 1
    simp only [radialMiddleScale,smul_sub,smul_smul,inv_mul_cancel₀ hpow.ne',one_smul]
    abel
  rw [mem_closedBall,dist_eq_norm,heq]
  calc
    _ ≤ ‖coord.toContinuousLinearMap‖*‖((2:ℝ)^j)⁻¹ •
      (C.radialMiddleScale coord p j z-v)‖ :=
        ContinuousLinearMap.le_opNorm coord.toContinuousLinearMap _
    _ = ‖coord.toContinuousLinearMap‖*(‖C.radialMiddleScale coord p j z-v‖/(2:ℝ)^j) := by
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hpow),div_eq_mul_inv,mul_comm
        ((2:ℝ)^j)⁻¹]
    _ ≤ max 1 ‖coord.toContinuousLinearMap‖*(r/(2:ℝ)^j) := by
      gcongr
      exact le_max_right _ _
    _ = (max 1 ‖coord.toContinuousLinearMap‖*r)/(2:ℝ)^j := by ring
    _ ≤ (C.side/(2:ℝ)^(u-j))/(2:ℝ)^j := div_le_div_of_nonneg_right hr hpow.le
    _ = _ := by rw [div_div,← pow_add,Nat.sub_add_cancel hju]

theorem radialMiddleScale_parent_law_bound
    (C : FrostmanCube d) (coord : E ≃L[ℝ] (Fin d → ℝ))
    (μ : Measure (Fin d → ℝ)) [IsProbabilityMeasure μ] (hroot : μ C.carrier = 1)
    {lam : ℝ} (hlam : 0<lam) (N M : ℕ) (hN : 0<N) (hM : 0<M)
    (hgap : (d:ℝ)*(1/(M:ℝ)+1/(N:ℝ)) ≤ lam)
    (ref : List (Fin d → Bool))
    (href : ref ∈ C.radialRetainedLeaves μ (ENNReal.ofReal (((2:ℝ)^N)^(-lam))) N)
    (s t q err : ℝ) (j k : ℕ) (hv : C.radialFixedContactValid μ lam N ref s t q err j k)
    (parent : List (Fin d → Bool)) (hparent : parent.length = j)
    (x : Fin d → ℝ) (hxQ : x ∈ (C.descend parent).carrier)
    (hx : x ∈ C.radialFixedLabelClass μ lam N M ref)
    (hgood : x ∉ C.radialFixedLabelDensityBad μ lam N M)
    (u : ℕ) (hju : j≤u) (huN : u≤N) (v : E) (r : ℝ)
    (hr : max 1 ‖coord.toContinuousLinearMap‖ * r ≤ C.side/(2:ℝ)^(u-j)) :
    let α := Measure.map (C.radialMiddleScale coord parent j)
      (radialActualParentLaw μ (C.radialFixedLabelClass μ lam N M ref) (C.descend parent).carrier)
    α (closedBall v r) ≤ (7^d:ℕ)*ENNReal.ofReal
      (((2:ℝ)^N)^(-t*((u:ℝ)/N-(j:ℝ)/N)+t/N+11*lam)) := by
  dsimp only
  rw [Measure.map_apply (C.radialMiddleScale_measurable coord parent j) isClosed_closedBall.measurableSet]
  apply (measure_mono (C.radialMiddleScale_preimage_ball coord parent j u hju v r hr)).trans
  have hprofile := hv.2.2.2.2.2.2.2.1 u hju huN
  have hh := C.radialFixedLabelClass_ball_of_slope μ hroot hlam N M hN hM hgap ref href
    j u hju huN parent hparent x hxQ hx hgood
    (coord (((2:ℝ)^j)⁻¹ • v+coord.symm (C.descend parent).origin))
    (C.side/(2:ℝ)^u) le_rfl (-t*((u:ℝ)/N-(j:ℝ)/N)+t/N+2*lam) hprofile
  convert hh using 4 <;> ring

end
end FrostmanCube
end Falconer
