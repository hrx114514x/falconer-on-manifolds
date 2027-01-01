import Falconer.ShiftedIntrinsicCollars
open Set MeasureTheory Metric ChartedSpace
open scoped Manifold
namespace Falconer
noncomputable section
variable {E M : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace M] [T2Space M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ,E) 1 M] [PreconnectedSpace M]
/-- The actual intrinsic distance on a compact coordinate collar has a
globally measurable extension, without making any claim about the
arbitrary values of a partial chart inverse outside its target. -/
theorem exists_intrinsic_coordinate_distance_extension
    {Q : M→E→ℝ} (hzero : ∀ p,Q p 0=0)
    (heven : ∀ p v,Q p (-v)=Q p v)
    (hhom : ∀ p v,Q p ((2:ℝ) • v)=4*Q p v)
    (hcover : ∀ x:M,∃ C : ShiftedIntrinsicMetricCollar Q,x∈C.carrier)
    (C : ShiftedIntrinsicMetricCollar Q) :
    ∃ D : E×E→ℝ, Measurable D ∧
      (∀ p∈closedBall C.center C.R×ˢclosedBall C.center C.R,
        D p=C.scale*intrinsicPathInfimum Q ((chartAt E C.z).symm p.1) ((chartAt E C.z).symm p.2)) := by
  classical
  letI : MetricSpace M := intrinsicMetricSpace_of_shifted_collar_cover hzero heven hhom hcover
  let K := closedBall C.center C.R
  let e := (chartAt E C.z).symm
  let D₀ : E×E→ℝ := fun p=>C.scale*dist (e p.1) (e p.2)
  have h₁ : ContinuousOn (fun p:E×E=>e p.1) (K×ˢK) :=
    e.continuousOn.comp continuous_fst.continuousOn (fun p hp=>C.hR hp.1)
  have h₂ : ContinuousOn (fun p:E×E=>e p.2) (K×ˢK) :=
    e.continuousOn.comp continuous_snd.continuousOn (fun p hp=>C.hR hp.2)
  have hD₀ : ContinuousOn D₀ (K×ˢK) :=
    continuous_const.continuousOn.mul (continuous_dist.continuousOn.comp (h₁.prodMk h₂) (mapsTo_univ _ _))
  let D := (K×ˢK).piecewise D₀ (fun _=>0)
  refine ⟨D,hD₀.measurable_piecewise continuous_const.continuousOn
    (isClosed_closedBall.measurableSet.prod isClosed_closedBall.measurableSet),?_⟩
  intro p hp
  change (K×ˢK).piecewise D₀ (fun _=>0) p = _
  rw [Set.piecewise, if_pos hp]
  rfl
end
end Falconer
