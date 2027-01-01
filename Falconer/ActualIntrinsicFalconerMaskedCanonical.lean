import Falconer.ActualIntrinsicFalconerRenMaskedCanonical
import Falconer.ActualRenNarrowUnconditional
open Set MeasureTheory Metric ChartedSpace
open scoped ENNReal NNReal Manifold InnerProductSpace ContDiff
namespace Falconer
noncomputable section
variable {E M : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [SecondCountableTopology E] [TopologicalSpace M] [T2Space M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ,E) 1 M] [PreconnectedSpace M] [SecondCountableTopology M]

/-- Strict compact intrinsic Riemannian Falconer reduced solely to
the actual masked local analytic shell estimate. All genuine even
and odd radial Ren incidence inputs are now supplied unconditionally,
on the same original chart geometry, measures and intrinsic metric.
This theorem does not assume any prepared radial relation or any
absolute continuity conclusion. -/
theorem intrinsic_falconer_of_actual_masked_shells_canonical
    {Q : M→E→ℝ} (hQ : ∀ x:M,∀ v≠0,0 < Q x v)
    (G : M→E→E→L[ℝ] E)
    (hG : ∀ z:M,ContDiffOn ℝ ∞ (G z) (chartAt E z).target)
    (hSym : ∀ z:M,∀ u∈(chartAt E z).target,∀ v w,⟪G z u v,w⟫_ℝ=⟪G z u w,v⟫_ℝ)
    (hpull : ∀ z:M,∀ u∈(chartAt E z).target,∀ v:E,
      ⟪G z u v,v⟫_ℝ=Q ((chartAt E z).symm u)
        (mfderivWithin 𝓘(ℝ,E) 𝓘(ℝ,E) (extChartAt 𝓘(ℝ,E) z).symm
          (range (𝓘(ℝ,E))) u v))
    (d : ℕ) (hd : 2 ≤ d) (b : OrthonormalBasis (Fin d) ℝ E)
    (coord : E≃L[ℝ] (Fin d→ℝ))
    (basis : OrthonormalBasis (Fin d) ℝ (RenGraphSampleSpace d))
    (hAnalytic : ∀ (z:M) (L:E≃L[ℝ] E),
      let o := chartAt E z z
      let U := (fun u:E=>o+L u) ⁻¹' (chartAt E z).target
      (actualMetricAffinePullback (G z) o L) 0=ContinuousLinearMap.id ℝ E →
      ∀ Dlaw : E×E→ℝ,Measurable Dlaw →
      (∀ p:E×E,p.1∈U→p.2∈U→
        Dlaw p=intrinsicPathInfimum Q ((chartAt E z).symm (o+L p.2))
          ((chartAt E z).symm (o+L p.1))) →
      ActualAffineMaskedAnalyticInput coord (G z) U Q 1 z o L Dlaw) :
    letI : MetricSpace M := intrinsicMetricSpace_of_positive_pullback hQ G (fun z=>(hG z).continuousOn) hpull
    ∀ K:Set M,IsCompact K→(d:ℝ≥0∞)/2 < dimH K→0  <  volume (distanceImage K K) := by
  exact intrinsic_falconer_of_actual_Ren_and_masked_shells_canonical hQ G hG hSym hpull
    d hd b coord basis (actualRenNarrowInput_unconditional hd basis) hAnalytic

end
end Falconer
