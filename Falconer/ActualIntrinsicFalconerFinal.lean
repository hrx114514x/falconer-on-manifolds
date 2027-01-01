import Falconer.ActualIntrinsicFalconerTinyVariableProviderCanonical
import Falconer.ActualAffineMetricPullbackArbitrary
import Falconer.ActualAffineChosenTinyVariableProvider
import Falconer.ActualLiteralActualTinyVariableProvider
open Set MeasureTheory Metric ChartedSpace
open scoped ENNReal NNReal Manifold InnerProductSpace ContDiff
namespace Falconer
noncomputable section
variable {E M : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [SecondCountableTopology E] [TopologicalSpace M] [T2Space M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ,E) 1 M] [PreconnectedSpace M] [SecondCountableTopology M]

/-- Strict compact Riemannian Falconer for the intrinsic distance.
All masked shell estimates are supplied by the actual metric pullback,
not imposed as hypotheses. -/
theorem intrinsic_falconer_actual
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
    (basis : OrthonormalBasis (Fin d) ℝ (RenGraphSampleSpace d)) :
    letI : MetricSpace M := intrinsicMetricSpace_of_positive_pullback hQ G (fun z=>(hG z).continuousOn) hpull
    ∀ K:Set M,IsCompact K→(d:ℝ≥0∞)/2<dimH K→0 < volume (distanceImage K K) := by
  classical
  let laws := tangent_quadratic_laws_of_pullback G hpull
  let cover := shiftedIntrinsicMetricCollar_cover_of_tangent_positive hQ G (fun z=>(hG z).continuousOn) hpull
  have hpaths := intrinsic_paths_of_shifted_collar_cover laws.1 laws.2.1 laws.2.2 cover
  haveI : Fact (Module.finrank ℝ E=d) := ⟨by rw [Module.finrank_eq_card_basis b.toBasis,Fintype.card_fin]⟩
  have hnz : ∃ x:E,‖x‖≠0 := ⟨b ⟨0,by omega⟩,by simp⟩
  apply intrinsic_falconer_of_actual_chosen_tiny_variable_provider_canonical hQ G hG hSym hpull d hd b coord basis
  intro z L o U hG0 Dlaw hLaw hDtrue
  have ho : o∈(chartAt E z).target := (chartAt E z).map_source (mem_chart_source E z)
  have hp : ∀ u∈(chartAt E z).target,∀ v≠0,0<⟪G z u v,v⟫_ℝ :=
      fun u hu=>positive_chart_pullback_of_tangent hQ hu (G z) (hpull z u hu)
  obtain ⟨hU,hU0,hG',hp',hSym'⟩ := actualAffine_metric_pullback_arbitrary
      (G z) (chartAt E z).target (chartAt E z).open_target o ho (hG z) hp (hSym z) L
  have hchart : (fun u:E=>o+L u) '' U⊆(chartAt E z).target := image_preimage_subset _ _
  have hDpath : ∀ p:E×E,p.1∈U→p.2∈U→Dlaw p=
        sInf ((fun P:IntrinsicPiecewisePath Q ((chartAt E z).symm (o+L p.2))
          ((chartAt E z).symm (o+L p.1))=>(1:ℝ)*P.length) '' univ) := by
      intro p hx hy
      rw [hDtrue p hx hy,intrinsicPathInfimum_scaled zero_lt_one (hpaths _ _),one_mul]
  exact actualLiteral_actual_tiny_variable_provider d hd b o L zero_lt_one hU hU0 hchart
    ((hG z).continuousOn.mono hchart) hG' hp' hSym' hG0
    (fun u hu v=>by simpa using hpull z u (hchart hu) v) hnz Dlaw hLaw hDpath
/-- Canonical dimension-indexed statement: the only remaining hypotheses
are the ordinary positive smooth Riemannian laws and a compact set of
strictly greater than half-dimensional Hausdorff dimension. -/
theorem intrinsic_falconer_actual_finrank
    {Q : M→E→ℝ} (hQ : ∀ x:M,∀ v≠0,0<Q x v)
    (G : M→E→E→L[ℝ] E)
    (hG : ∀ z:M,ContDiffOn ℝ ∞ (G z) (chartAt E z).target)
    (hSym : ∀ z:M,∀ u∈(chartAt E z).target,∀ v w,⟪G z u v,w⟫_ℝ=⟪G z u w,v⟫_ℝ)
    (hpull : ∀ z:M,∀ u∈(chartAt E z).target,∀ v:E,
      ⟪G z u v,v⟫_ℝ=Q ((chartAt E z).symm u)
        (mfderivWithin 𝓘(ℝ,E) 𝓘(ℝ,E) (extChartAt 𝓘(ℝ,E) z).symm
          (range (𝓘(ℝ,E))) u v))
    (hd : 2≤Module.finrank ℝ E) :
    letI : MetricSpace M := intrinsicMetricSpace_of_positive_pullback hQ G (fun z=>(hG z).continuousOn) hpull
    ∀ K:Set M,IsCompact K→((Module.finrank ℝ E:ℕ):ℝ≥0∞)/2<dimH K→0 < volume (distanceImage K K) := by
  let d := Module.finrank ℝ E
  let b := stdOrthonormalBasis ℝ E
  exact intrinsic_falconer_actual hQ G hG hSym hpull d hd b
    b.toBasis.equivFun.toContinuousLinearEquiv (EuclideanSpace.basisFun (Fin d) ℝ)

end
end Falconer
