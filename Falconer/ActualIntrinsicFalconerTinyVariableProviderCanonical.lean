import Falconer.ActualIntrinsicFalconerChosenShiftedMaskedSmallCanonical
import Falconer.ActualAffineChosenTinyVariableProvider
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
theorem intrinsic_falconer_of_actual_chosen_tiny_variable_provider_canonical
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
    (hProvide : ∀ (z:M) (L:E≃L[ℝ] E),
      let o := chartAt E z z
      let U := (fun u:E=>o+L u) ⁻¹' (chartAt E z).target
      (actualMetricAffinePullback (G z) o L) 0=ContinuousLinearMap.id ℝ E →
      ∀ Dlaw : E×E→ℝ,Measurable Dlaw →
      (∀ p:E×E,p.1∈U→p.2∈U→
        Dlaw p=intrinsicPathInfimum Q ((chartAt E z).symm (o+L p.2))
          ((chartAt E z).symm (o+L p.1))) →
      ActualAffineChosenTinyVariableAnalyticInput d Q 1 z o L Dlaw) :
    letI : MetricSpace M := intrinsicMetricSpace_of_positive_pullback hQ G (fun z=>(hG z).continuousOn) hpull
    ∀ K:Set M,IsCompact K→(d:ℝ≥0∞)/2<dimH K→0 < volume (distanceImage K K) := by
  apply intrinsic_falconer_of_actual_chosen_shifted_masked_shells_small_canonical hQ G hG hSym hpull d hd b coord basis
  intro z L o U hG0 Dlaw hLaw hDtrue
  have hf : ContDiff ℝ ∞ (fun u:E=>o+L u) := contDiff_const.add L.toContinuousLinearMap.contDiff
  have hG' : ContDiffOn ℝ ∞ (actualMetricAffinePullback (G z) o L) U := by
    unfold actualMetricAffinePullback
    exact contDiffOn_const.clm_comp (((hG z).comp hf.contDiffOn (fun u hu=>hu)).clm_comp contDiffOn_const)
  exact actual_affine_chosenShiftedMaskedAnalyticInputSmall_of_tiny_variable hd coord (G z) U Q 1 z o L Dlaw
    hG'.continuousOn hLaw (hProvide z L hG0 Dlaw hLaw hDtrue)
end
end Falconer
