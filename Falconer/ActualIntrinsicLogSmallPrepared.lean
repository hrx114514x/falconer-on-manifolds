import Falconer.ActualShiftedIntrinsicLocalRelation
import Falconer.ActualLocalProbabilityRelation
import Falconer.SmoothPatchTransverseOriginalAC
import Falconer.MetricLogShiftedShared
import Falconer.ActualSmallShiftedCollar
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
theorem intrinsic_falconer_of_actual_log_small_preparation
    {Q : M→E→ℝ} (hQ : ∀ x:M,∀ v≠0,0<Q x v)
    (G : M→E→E→L[ℝ] E)
    (hG : ∀ z:M,ContDiffOn ℝ ∞ (G z) (chartAt E z).target)
    (hSym : ∀ z:M,∀ u∈(chartAt E z).target,∀ v w,⟪G z u v,w⟫_ℝ=⟪G z u w,v⟫_ℝ)
    (hpull : ∀ z:M,∀ u∈(chartAt E z).target,∀ v:E,
      ⟪G z u v,v⟫_ℝ=Q ((chartAt E z).symm u)
        (mfderivWithin 𝓘(ℝ,E) 𝓘(ℝ,E) (extChartAt 𝓘(ℝ,E) z).symm
          (range (𝓘(ℝ,E))) u v))
    (d : ℕ) (hd : 2≤d) (b : OrthonormalBasis (Fin d) ℝ E)
    (hlocal : ∀ z:M,∀ δ>0,∀ Log:E×E→E,
      ContDiffOn ℝ ∞ Log (closedBall (chartAt E z z,chartAt E z z) δ)→
      (∀ x y:E,x∈closedBall (chartAt E z z) δ→y∈closedBall (chartAt E z z) δ→
        coordinateMetricSpeed (G z) x (Log (x,y))=intrinsicPathInfimum Q ((chartAt E z).symm x) ((chartAt E z).symm y))→
      ∀ (S T:Set E),IsCompact S→IsCompact T→S⊆closedBall (chartAt E z z) (δ/2)→T⊆closedBall (chartAt E z z) (δ/2)→
      UniformlySeparated S T→∀ (s:ℝ),(d:ℝ)/2<s→∀ (μ ν:Measure E),
        IsProbabilityMeasure μ→IsProbabilityMeasure ν→FrostmanBound μ s→FrostmanBound ν s→
        μ Sᶜ=0→ν Tᶜ=0→
        ∃ (Γ : Set (E×E)) (D : E×E→ℝ),Γ⊆S×ˢT ∧ 0<(μ.prod ν) Γ ∧
          Measurable D ∧ (∀ p∈Γ,D p=coordinateMetricSpeed (G z) p.1 (Log p)) ∧
          ((μ.prod ν).restrict Γ).map D≪volume) :
    letI : MetricSpace M := intrinsicMetricSpace_of_positive_pullback hQ G (fun z=>(hG z).continuousOn) hpull
    ∀ K : Set M,IsCompact K→(d:ℝ≥0∞)/2<dimH K→0<volume (distanceImage K K) := by
  let laws := tangent_quadratic_laws_of_pullback G hpull
  let cover := shiftedIntrinsicMetricCollar_cover_of_tangent_positive hQ G (fun z=>(hG z).continuousOn) hpull
  have hpaths := intrinsic_paths_of_shifted_collar_cover laws.1 laws.2.1 laws.2.2 cover
  let P := fun C : ShiftedIntrinsicMetricCollar Q=>C.scale=1 ∧ C.center=chartAt E C.z C.z ∧
    ∃ δ>0, C.r≤δ/2 ∧ ∃ Log:E×E→E,
      ContDiffOn ℝ ∞ Log (closedBall (chartAt E C.z C.z,chartAt E C.z C.z) δ) ∧
      (∀ x y:E,x∈closedBall (chartAt E C.z C.z) δ→y∈closedBall (chartAt E C.z C.z) δ→
        coordinateMetricSpeed (G C.z) x (Log (x,y))=intrinsicPathInfimum Q ((chartAt E C.z).symm x) ((chartAt E C.z).symm y))
  have hcoverP : ∀ z:M,∃ C : ShiftedIntrinsicMetricCollar Q,z∈C.carrier ∧ P C := by
    intro z
    let o := chartAt E z z
    have ho : o∈(chartAt E z).target := (chartAt E z).map_source (mem_chart_source E z)
    have hp : ∀ u∈(chartAt E z).target,∀ v≠0,0<⟪G z u v,v⟫_ℝ :=
      fun u hu=>positive_chart_pullback_of_tangent hQ hu (G z) (hpull z u hu)
    obtain ⟨δ,hδ,S,T,T₀,Exp,Log,Ray,hS,hT,hT₀,hS0,hT₀0,hδsub,hT₀T,hExp,hLog,hRay,hRight,hLeft,
      hzero,hscale,hFlow,hRev,hGauss,hIntrinsic⟩ := exists_metricLog_shifted_intrinsic_shared z o
        (scale:=1) zero_lt_one (chartAt E z).open_target ho (Subset.rfl) (hG z) hp (hSym z)
        (fun u hu v=>by simpa using hpull z u hu v)
    obtain ⟨C,hCz,hCc,hCs,hCG,hCr,hzC⟩ := exists_small_shiftedIntrinsicMetricCollar_of_positive_pullback
      (half_pos hδ) (chartAt E z).open_target ho (Subset.rfl) (G z) (hG z).continuousOn hp (hpull z)
    refine ⟨C,hzC,hCs,?_,δ,hδ,hCr,Log,?_,?_⟩
    · rw [hCz]; exact hCc
    · rw [hCz]; exact hLog.mono (hδsub.trans hT₀T)
    · rw [hCz]
      intro x y hx hy
      have hh := hIntrinsic x y hx hy
      rw [intrinsicPathInfimum_scaled zero_lt_one (hpaths _ _),one_mul] at hh
      exact hh.symm
  refine shifted_intrinsic_falconer_of_local_measurable_relation laws.1 laws.2.1 laws.2.2 cover P hcoverP d hd b ?_
  intro C hPC K hK hKor s μ hs hfin hF hμ S T hS hT hSK hTK hsep hμS hμT
  obtain ⟨hCs,hCc,δ,hδ,hCr,Log,hLog,hEq⟩ := hPC
  letI : IsFiniteMeasure μ := hfin
  let μ' := (μ S)⁻¹ • μ.restrict S
  let ν' := (μ T)⁻¹ • μ.restrict T
  obtain ⟨hμ'p,hμ's,hμ'F⟩ := smoothPatch_normalized_restrict_frostman μ S hS.measurableSet hμS hF
  obtain ⟨hν'p,hν's,hν'F⟩ := smoothPatch_normalized_restrict_frostman μ T hT.measurableSet hμT hF
  have hsub : closedBall C.center C.r⊆closedBall (chartAt E C.z C.z) (δ/2) := by
    rw [←hCc]; exact closedBall_subset_closedBall hCr
  obtain ⟨Γ,D,hΓ,hpos,hD,hDLog,hac⟩ := hlocal C.z δ hδ Log hLog hEq S T hS hT
    (hSK.trans (hKor.trans hsub)) (hTK.trans (hKor.trans hsub)) hsep s hs μ' ν'
    hμ'p hν'p hμ'F hν'F hμ's hν's
  obtain ⟨hpos',hac'⟩ := preparedRelation_original_of_normalized μ μ S T hμS hμT Γ hΓ D hD hpos hac
  refine ⟨Γ,D,hΓ,hpos',hD,?_,hac'⟩
  intro p hp
  have hsub' := closedBall_subset_closedBall (x:=chartAt E C.z C.z) (half_le_self hδ.le)
  rw [hDLog p hp,hEq p.1 p.2 (hsub' (hsub (hKor (hSK (hΓ hp).1)))) (hsub' (hsub (hKor (hTK (hΓ hp).2)))),hCs,one_mul]
end
end Falconer
