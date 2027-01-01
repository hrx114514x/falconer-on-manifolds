import Falconer.ActualIntrinsicLogSmallPrepared
import Falconer.ActualPositiveRootPair
open Set MeasureTheory Metric ChartedSpace
open scoped ENNReal NNReal Manifold InnerProductSpace ContDiff
namespace Falconer
noncomputable section
variable {E M : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace M] [T2Space M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ,E) 1 M] [PreconnectedSpace M]
  [SecondCountableTopology M]
/-- The genuinely smooth local logarithm is obtained at every arbitrary
atlas center, then the positive original Frostman pair is chosen in a
smaller intrinsic collar. The remaining local analytic input refers
only to the actual logarithmic distance, not a separately postulated
global distance or independently chosen phase. -/
theorem intrinsic_falconer_of_actual_log_root_preparation
    {Q : M→E→ℝ} (hQ : ∀ x:M,∀ v≠0,0<Q x v)
    (G : M→E→E→L[ℝ] E)
    (hG : ∀ z:M,ContDiffOn ℝ ∞ (G z) (chartAt E z).target)
    (hSym : ∀ z:M,∀ u∈(chartAt E z).target,∀ v w,⟪G z u v,w⟫_ℝ=⟪G z u w,v⟫_ℝ)
    (hpull : ∀ z:M,∀ u∈(chartAt E z).target,∀ v:E,
      ⟪G z u v,v⟫_ℝ=Q ((chartAt E z).symm u)
        (mfderivWithin 𝓘(ℝ,E) 𝓘(ℝ,E) (extChartAt 𝓘(ℝ,E) z).symm
          (range (𝓘(ℝ,E))) u v))
    (d : ℕ) (hd : 2≤d) (b : OrthonormalBasis (Fin d) ℝ E) (coord : E≃L[ℝ] (Fin d→ℝ))
    (hlocal : ∀ z:M,∀ δ>0,∀ Log:E×E→E,
      ContDiffOn ℝ ∞ Log (closedBall (chartAt E z z,chartAt E z z) δ)→
      (∀ x y:E,x∈closedBall (chartAt E z z) δ→y∈closedBall (chartAt E z z) δ→
        coordinateMetricSpeed (G z) x (Log (x,y))=intrinsicPathInfimum Q ((chartAt E z).symm x) ((chartAt E z).symm y))→
      ∀ (s:ℝ),(d:ℝ)/2<s→
      ∀ (C C' : FrostmanCube d) (P Z : Set E),
      IsCompact P → IsCompact Z → Convex ℝ P → Convex ℝ Z → Disjoint P Z →
      P⊆closedBall (chartAt E z z) δ → Z⊆closedBall (chartAt E z z) δ →
      (∀ y∈C.carrier,coord.symm y∈P) → (∀ y∈C'.carrier,coord.symm y∈Z) →
      ∀ (μ' ν' : Measure E),IsProbabilityMeasure μ' → IsProbabilityMeasure ν' →
      μ' Pᶜ=0 → ν' Zᶜ=0 → (μ'.map coord) C.carrier=1 → (ν'.map coord) C'.carrier=1 →
      FrostmanBound μ' s → FrostmanBound ν' s →
      ∃ (Γ:Set (E×E)) (D:E×E→ℝ),Γ⊆P×ˢZ ∧ 0<(μ'.prod ν') Γ ∧
        Measurable D ∧ (∀ p∈Γ,D p=coordinateMetricSpeed (G z) p.1 (Log p)) ∧
        ((μ'.prod ν').restrict Γ).map D≪volume) :
    letI : MetricSpace M := intrinsicMetricSpace_of_positive_pullback hQ G (fun z=>(hG z).continuousOn) hpull
    ∀ K : Set M,IsCompact K→(d:ℝ≥0∞)/2<dimH K→0<volume (distanceImage K K) := by
  refine intrinsic_falconer_of_actual_log_small_preparation hQ G hG hSym hpull d hd b ?_
  intro z δ hδ Log hLog hEq S T hS hT hSsub hTsub hsep s hs μ ν hμ hν hFμ hFν hμS hνT
  letI : IsProbabilityMeasure μ := hμ
  letI : IsProbabilityMeasure ν := hν
  have hμSpos : 0<μ S := by
    have hh := measure_add_measure_compl (μ:=μ) hS.measurableSet
    rw [hμS,add_zero,measure_univ] at hh
    rw [hh]; exact zero_lt_one
  have hνTpos : 0<ν T := by
    have hh := measure_add_measure_compl (μ:=ν) hT.measurableSet
    rw [hνT,add_zero,measure_univ] at hh
    rw [hh]; exact zero_lt_one
  exact positive_prepared_relation_of_actual_root_pairs coord μ ν S T hS hT hμSpos hνTpos hsep
    s hFμ hFν (chartAt E z z) δ hδ hSsub hTsub (fun p=>coordinateMetricSpeed (G z) p.1 (Log p))
    (hlocal z δ hδ Log hLog hEq s hs)
end
end Falconer
