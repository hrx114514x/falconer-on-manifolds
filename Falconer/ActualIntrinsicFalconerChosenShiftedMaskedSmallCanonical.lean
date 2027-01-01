import Falconer.ActualIntrinsicFalconerChosenShiftedMaskedSmall
import Falconer.ActualRenNarrowUnconditional
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
open Set MeasureTheory Metric ChartedSpace
open scoped ENNReal NNReal Manifold InnerProductSpace ContDiff
namespace Falconer
noncomputable section
variable {E M : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [SecondCountableTopology E] [TopologicalSpace M] [T2Space M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ,E) 1 M] [PreconnectedSpace M] [SecondCountableTopology M]
/-- No auxiliary existence assumptions on smooth bump functions or
Haar measures remain: use the standard finite-dimensional bump
instance and basis Haar measures in the actual geometric proof. -/
theorem intrinsic_falconer_of_actual_chosen_shifted_masked_shells_small_canonical
    {Q : M→E→ℝ} (hQ : ∀ x:M,∀ v≠0,0<Q x v)
    (G : M→E→E→L[ℝ] E)
    (hG : ∀ z:M,ContDiffOn ℝ ∞ (G z) (chartAt E z).target)
    (hSym : ∀ z:M,∀ u∈(chartAt E z).target,∀ v w,⟪G z u v,w⟫_ℝ=⟪G z u w,v⟫_ℝ)
    (hpull : ∀ z:M,∀ u∈(chartAt E z).target,∀ v:E,
      ⟪G z u v,v⟫_ℝ=Q ((chartAt E z).symm u)
        (mfderivWithin 𝓘(ℝ,E) 𝓘(ℝ,E) (extChartAt 𝓘(ℝ,E) z).symm
          (range (𝓘(ℝ,E))) u v))
    (d : ℕ) (hd : 2≤d) (b : OrthonormalBasis (Fin d) ℝ E)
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
      ActualAffineChosenShiftedMaskedAnalyticInputSmall coord (G z) U Q 1 z o L Dlaw) :
    letI : MetricSpace M := intrinsicMetricSpace_of_positive_pullback hQ G (fun z=>(hG z).continuousOn) hpull
    ∀ K:Set M,IsCompact K→(d:ℝ≥0∞)/2<dimH K→0 < volume (distanceImage K K) := by
  exact intrinsic_falconer_of_actual_chosen_shifted_masked_shells_small hQ G hG hSym hpull d hd b coord
    b.toBasis.addHaar basis basis.toBasis.addHaar
    (Module.finBasis ℝ (RenGraphSampleSpace d→L[ℝ] RenGraphSampleSpace d)).addHaar hAnalytic
end
end Falconer
