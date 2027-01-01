import Falconer.ActualShiftedIntrinsicLocalRelation
import Falconer.ActualLocalProbabilityRelation
import Falconer.SmoothPatchTransverseOriginalAC

open Set MeasureTheory Metric ChartedSpace
open scoped ENNReal NNReal Manifold InnerProductSpace
namespace Falconer
noncomputable section
variable {E M : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace M] [T2Space M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ,E) 1 M] [PreconnectedSpace M]
  [SecondCountableTopology M]
/-- For an arbitrary positive actual tangent metric, the strict compact
Falconer statement reduces to obtaining one positive prepared relation
under the two original normalized separated endpoint laws. The local
phase need only agree with the genuine distance on that relation. -/
theorem intrinsic_falconer_of_normalized_local_relation
    {Q : M→E→ℝ} (hQ : ∀ x:M,∀ v≠0,0<Q x v)
    (G : M→E→E→L[ℝ] E)
    (hG : ∀ z:M,ContinuousOn (G z) (chartAt E z).target)
    (hpull : ∀ z:M,∀ u∈(chartAt E z).target,∀ v:E,
      ⟪G z u v,v⟫_ℝ=Q ((chartAt E z).symm u)
        (mfderivWithin 𝓘(ℝ,E) 𝓘(ℝ,E) (extChartAt 𝓘(ℝ,E) z).symm
          (range (𝓘(ℝ,E))) u v))
    (d : ℕ) (hd : 2≤d) (b : OrthonormalBasis (Fin d) ℝ E)
    (hlocal : ∀ C : ShiftedIntrinsicMetricCollar Q,C.G=G C.z→C.scale=1→
      ∀ (S T:Set E),IsCompact S→IsCompact T→S⊆closedBall C.center C.r→T⊆closedBall C.center C.r→
      UniformlySeparated S T→∀ (s:ℝ),(d:ℝ)/2<s→∀ (μ ν:Measure E),
        IsProbabilityMeasure μ→IsProbabilityMeasure ν→FrostmanBound μ s→FrostmanBound ν s→
        μ Sᶜ=0→ν Tᶜ=0→
        ∃ (Γ : Set (E×E)) (D : E×E→ℝ),Γ⊆S×ˢT ∧ 0<(μ.prod ν) Γ ∧
          Measurable D ∧ (∀ p∈Γ,D p=C.scale*intrinsicPathInfimum Q ((chartAt E C.z).symm p.1) ((chartAt E C.z).symm p.2)) ∧
          ((μ.prod ν).restrict Γ).map D≪volume) :
    letI : MetricSpace M := intrinsicMetricSpace_of_positive_pullback hQ G hG hpull
    ∀ K : Set M,IsCompact K→(d:ℝ≥0∞)/2<dimH K→0<volume (distanceImage K K) := by
  let laws := tangent_quadratic_laws_of_pullback G hpull
  let cover := shiftedIntrinsicMetricCollar_cover_of_tangent_positive hQ G hG hpull
  have hcoverP : ∀ z:M,∃ C : ShiftedIntrinsicMetricCollar Q,
      z∈C.carrier ∧ C.G=G C.z ∧ C.scale=1 := by
    intro z
    have hz := (chartAt E z).map_source (mem_chart_source E z)
    obtain ⟨C,hCz,hCs,hCG,hzC⟩ := exists_shiftedIntrinsicMetricCollar_of_positive_pullback
      (chartAt E z).open_target hz (Subset.rfl) (G z) (hG z)
      (fun u hu => positive_chart_pullback_of_tangent hQ hu (G z) (hpull z u hu)) (hpull z)
    exact ⟨C,hzC,by rw [hCz,hCG],hCs⟩
  refine shifted_intrinsic_falconer_of_local_measurable_relation laws.1 laws.2.1 laws.2.2 cover
    (fun C=>C.G=G C.z ∧ C.scale=1) hcoverP d hd b ?_
  intro C hPC K hK hKor s μ hs hfin hF hμ S T hS hT hSK hTK hsep hμS hμT
  letI : IsFiniteMeasure μ := hfin
  let μ' := (μ S)⁻¹ • μ.restrict S
  let ν' := (μ T)⁻¹ • μ.restrict T
  obtain ⟨hμ'p,hμ's,hμ'F⟩ := smoothPatch_normalized_restrict_frostman μ S hS.measurableSet hμS hF
  obtain ⟨hν'p,hν's,hν'F⟩ := smoothPatch_normalized_restrict_frostman μ T hT.measurableSet hμT hF
  obtain ⟨Γ,D,hΓ,hpos,hD,hEq,hac⟩ := hlocal C hPC.1 hPC.2 S T hS hT (hSK.trans hKor) (hTK.trans hKor)
    hsep s hs μ' ν' hμ'p hν'p hμ'F hν'F hμ's hν's
  obtain ⟨hpos',hac'⟩ := preparedRelation_original_of_normalized μ μ S T hμS hμT Γ hΓ D hD hpos hac
  exact ⟨Γ,D,hΓ,hpos',hD,hEq,hac'⟩
end
end Falconer
