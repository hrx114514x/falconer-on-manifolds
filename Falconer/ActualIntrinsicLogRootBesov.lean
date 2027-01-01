import Falconer.ActualIntrinsicCompactBesov
import Falconer.ActualRootPairsBesov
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
theorem intrinsic_besov_of_actual_log_root_preparation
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
      ∀ (t:ℝ),(d:ℝ)/2<t → t<(d:ℝ)/2+1/2 →
      ∀ (C C' : FrostmanCube d) (P Z : Set E),
      IsCompact P → IsCompact Z → Convex ℝ P → Convex ℝ Z → Disjoint P Z →
      P⊆closedBall (chartAt E z z) δ → Z⊆closedBall (chartAt E z z) δ →
      (∀ y∈C.carrier,coord.symm y∈P) → (∀ y∈C'.carrier,coord.symm y∈Z) →
      ∀ (μ' ν' : Measure E),IsProbabilityMeasure μ' → IsProbabilityMeasure ν' →
      μ' Pᶜ=0 → ν' Zᶜ=0 → (μ'.map coord) C.carrier=1 → (ν'.map coord) C'.carrier=1 →
      FrostmanBound μ' t → FrostmanBound ν' t →
      ∃ (Γ : Set (E×E)) (D:E×E→ℝ) (w:ℝ→ℝ) (wmin wmax:ℝ),
        MeasurableSet Γ ∧ Γ⊆P×ˢZ ∧ 0 < (μ'.prod ν') Γ ∧
        Measurable D ∧ (∀ p∈Γ,D p=coordinateMetricSpeed (G z) p.1 (Log p)) ∧ Measurable w ∧ 0<wmin ∧
        (∀ x,wmin≤w x) ∧ (∀ x,w x≤wmax) ∧
        ActualBesovPowerLaw ((((μ'.prod ν').restrict Γ).map D).withDensity (fun y=>ENNReal.ofReal (w y)))) :
    letI : MetricSpace M := intrinsicMetricSpace_of_positive_pullback hQ G (fun z=>(hG z).continuousOn) hpull
    ∀ K : Set M,IsCompact K → (d:ℝ≥0∞)/2<dimH K →
      ∃ β:Measure ℝ,IsProbabilityMeasure β ∧ β (distanceImage K K)ᶜ=0 ∧ ActualBesovPowerLaw β := by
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
  refine intrinsic_compact_besov_of_local_probability laws.1 laws.2.1 laws.2.2 cover P hcoverP d hd b ?_
  intro C hPC S T hS hT hSC hTC hsep t ht ht' μ ν hμ hν hFμ hFν hμS hνT
  obtain ⟨hCs,hCc,δ,hδ,hCr,Log,hLog,hEq⟩ := hPC
  letI : IsProbabilityMeasure μ := hμ
  letI : IsProbabilityMeasure ν := hν
  have hμpos : 0<μ S := by
    have hh := measure_add_measure_compl (μ:=μ) hS.measurableSet
    rw [hμS,add_zero,measure_univ] at hh
    rw [hh]; exact zero_lt_one
  have hνpos : 0<ν T := by
    have hh := measure_add_measure_compl (μ:=ν) hT.measurableSet
    rw [hνT,add_zero,measure_univ] at hh
    rw [hh]; exact zero_lt_one
  have hsub : closedBall C.center C.r⊆closedBall (chartAt E C.z C.z) (δ/2) := by
    rw [←hCc]; exact closedBall_subset_closedBall hCr
  have hsub' := closedBall_subset_closedBall (x:=chartAt E C.z C.z) (half_le_self hδ.le)
  letI : MetricSpace M := intrinsicMetricSpace_of_shifted_collar_cover laws.1 laws.2.1 laws.2.2 cover
  let e := (chartAt E C.z).symm
  let J := (fun p:E×E=>intrinsicPathInfimum Q (e p.1) (e p.2)) '' (S×ˢT)
  have h₁ : ContinuousOn (fun p:E×E=>e p.1) (S×ˢT) :=
    e.continuousOn.comp continuous_fst.continuousOn
      (fun p hp=>C.hR (closedBall_subset_closedBall C.r_lt_R.le (hSC hp.1)))
  have h₂ : ContinuousOn (fun p:E×E=>e p.2) (S×ˢT) :=
    e.continuousOn.comp continuous_snd.continuousOn
      (fun p hp=>C.hR (closedBall_subset_closedBall C.r_lt_R.le (hTC hp.2)))
  have hJ : IsCompact J := by
    change IsCompact ((fun p:E×E=>dist (e p.1) (e p.2)) '' (S×ˢT))
    exact (hS.prod hT).image_of_continuousOn
      (continuous_dist.continuousOn.comp (h₁.prodMk h₂) (mapsTo_univ _ _))
  have hJphase : ∀ p∈S×ˢT,coordinateMetricSpeed (G C.z) p.1 (Log p)∈J := by
    intro p hp
    rw [hEq p.1 p.2 (hsub' (hsub (hSC hp.1))) (hsub' (hsub (hTC hp.2)))]
    exact mem_image_of_mem _ hp
  exact besov_probability_of_actual_root_pairs coord μ ν S T hS hT hμpos hνpos hsep
    t hFμ hFν (chartAt E C.z C.z) δ hδ (hSC.trans hsub) (hTC.trans hsub)
    (fun p=>coordinateMetricSpeed (G C.z) p.1 (Log p)) J hJ.measurableSet hJphase
    (hlocal C.z δ hδ Log hLog hEq t ht ht')
end
end Falconer
