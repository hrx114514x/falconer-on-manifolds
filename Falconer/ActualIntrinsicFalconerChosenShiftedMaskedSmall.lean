import Falconer.ActualAffineLocalChosenShiftedACRadiusSmall
import Falconer.ActualIntrinsicCompactCoordinatePairFixedS
import Falconer.ActualIntrinsicNarrowExponent
import Falconer.ActualIntrinsicCompactBesov
import Falconer.ActualAffineOriginalMeasures
import Falconer.ActualSmallShiftedCollar
open Set MeasureTheory Metric ChartedSpace
open scoped ENNReal NNReal Manifold InnerProductSpace ContDiff
namespace Falconer
noncomputable section
variable {E M : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [SecondCountableTopology E] [TopologicalSpace M] [T2Space M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ,E) 1 M] [PreconnectedSpace M] [SecondCountableTopology M]

set_option maxHeartbeats 4000000 in
/-- Strict compact Riemannian Falconer, conditional only on the chosen
actual weighted local masked shells. The exponent is selected before the local phase family.
The metric is the actual intrinsic path-infimum metric induced by the
given positive smooth tangent quadratic laws. Hausdorff dimension is
that metric's dimension; the global distance image is not replaced by
a separate chart norm. The original Frostman probabilities are
transported by the same actual affine chart normalizer, and their
positive original restricted distance law gives positive length. -/
theorem intrinsic_falconer_of_actual_chosen_shifted_masked_shells_small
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
    [HasContDiffBump E] [HasContDiffBump (FixedFrameMorseParameter E)]
    [HasContDiffBump (FixedFrameMorseParameter E × EuclideanSpace ℝ (Fin (d-1)))]
    (vol : Measure E) [vol.IsAddHaarMeasure]
    (basis : OrthonormalBasis (Fin d) ℝ (RenGraphSampleSpace d))
    (volE : Measure (RenGraphSampleSpace d)) [volE.IsAddHaarMeasure]
    (volP : Measure (RenGraphSampleSpace d→L[ℝ] RenGraphSampleSpace d)) [volP.IsAddHaarMeasure]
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
  classical
  let laws := tangent_quadratic_laws_of_pullback G hpull
  let cover := shiftedIntrinsicMetricCollar_cover_of_tangent_positive hQ G (fun z=>(hG z).continuousOn) hpull
  have hpaths := intrinsic_paths_of_shifted_collar_cover laws.1 laws.2.1 laws.2.2 cover
  letI : MetricSpace M := intrinsicMetricSpace_of_shifted_collar_cover laws.1 laws.2.1 laws.2.2 cover
  haveI : Fact (Module.finrank ℝ E=d) := ⟨by rw [Module.finrank_eq_card_basis b.toBasis,Fintype.card_fin]⟩
  have hnz : ∃ x:E,‖x‖≠0 := ⟨b ⟨0,by omega⟩,by simp⟩
  intro K hK hdim
  obtain ⟨s,hspos,hs,hsUpper,hsdim⟩ := exists_narrow_nnreal_strict_dimension d hd hdim
  let P := fun C : ShiftedIntrinsicMetricCollar Q=>C.scale=1 ∧ C.center=chartAt E C.z C.z ∧
    ∃ L:E≃L[ℝ] E,∃ r>0,∃ Dlaw:E×E→ℝ,
      Measurable Dlaw ∧
      (actualMetricAffineHomeomorph (chartAt E C.z C.z) L).symm '' closedBall C.center C.r⊆closedBall 0 (r/2) ∧
      (∀ x y:E,x∈closedBall (0:E) (r/2)→y∈closedBall (0:E) (r/2)→
        Dlaw (x,y)=intrinsicPathInfimum Q
          ((chartAt E C.z).symm (chartAt E C.z C.z+L y))
          ((chartAt E C.z).symm (chartAt E C.z C.z+L x))) ∧
      (∀ (μ ν:Measure E) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν],
        FrostmanBound μ s→FrostmanBound ν s→
        ∀ R : Set (E×E),MeasurableSet R →
        R⊆{p : E×E | p∈ball (0:E×E) r ∧ p.1≠p.2} →
        0 < (μ.prod ν) R →
        ∃ Γ⊆R,MeasurableSet Γ ∧ 0 < (μ.prod ν) Γ ∧ ((μ.prod ν).restrict Γ).map Dlaw≪volume)
  have hcoverP : ∀ z:M,∃ C : ShiftedIntrinsicMetricCollar Q,z∈C.carrier ∧ P C := by
    intro z
    let o := chartAt E z z
    have ho : o∈(chartAt E z).target := (chartAt E z).map_source (mem_chart_source E z)
    have hp : ∀ u∈(chartAt E z).target,∀ v≠0,0<⟪G z u v,v⟫_ℝ :=
      fun u hu=>positive_chart_pullback_of_tangent hQ hu (G z) (hpull z u hu)
    obtain ⟨L,hU,hU0,hG',hG0,hp',hSym'⟩ := exists_actual_affine_normalized_metric
      (G z) (chartAt E z).target (chartAt E z).open_target o ho (hG z) hp (hSym z)
    let U := (fun u:E=>o+L u) ⁻¹' (chartAt E z).target
    have hchart : (fun u:E=>o+L u) '' U⊆(chartAt E z).target := image_preimage_subset _ _
    let e := (chartAt E z).symm
    let F := fun u:E=>o+L u
    let D₀ : E×E→ℝ := fun p=>dist (e (F p.2)) (e (F p.1))
    have h₁ : ContinuousOn (fun p:E×E=>e (F p.1)) (U×ˢU) :=
      e.continuousOn.comp ((continuous_const.add L.continuous).comp continuous_fst).continuousOn
        (fun p hp=>hp.1)
    have h₂ : ContinuousOn (fun p:E×E=>e (F p.2)) (U×ˢU) :=
      e.continuousOn.comp ((continuous_const.add L.continuous).comp continuous_snd).continuousOn
        (fun p hp=>hp.2)
    have hD₀ : ContinuousOn D₀ (U×ˢU) :=
      continuous_dist.continuousOn.comp (h₂.prodMk h₁) (mapsTo_univ _ _)
    let Dlaw := (U×ˢU).piecewise D₀ (fun _=>0)
    have hLaw : Measurable Dlaw := hD₀.measurable_piecewise continuousOn_const (hU.prod hU).measurableSet
    have hDtrue : ∀ p:E×E,p.1∈U→p.2∈U→Dlaw p=
        intrinsicPathInfimum Q (e (F p.2)) (e (F p.1)) := by
      intro p hx hy
      change (U×ˢU).piecewise D₀ (fun _=>0) p=_
      rw [piecewise_eq_of_mem _ _ _ (show p∈U×ˢU from ⟨hx,hy⟩)]
      rfl
    have hDpath : ∀ p:E×E,p.1∈U→p.2∈U→Dlaw p=
        sInf ((fun P:IntrinsicPiecewisePath Q (e (F p.2)) (e (F p.1))=>(1:ℝ)*P.length) '' univ) := by
      intro p hx hy
      rw [hDtrue p hx hy,intrinsicPathInfimum_scaled zero_lt_one (hpaths _ _),one_mul]
    obtain ⟨r,hr,hballU,hLocal⟩ := exists_actual_affine_positive_local_chosen_shifted_ac_radius_small d hd coord vol b.repr basis volE volP
      o L (scale:=1) zero_lt_one hU hU0 hchart ((hG z).continuousOn.mono hchart) hG' hp' hSym' hG0
      (fun u hu v=>by simpa using hpull z u (hchart hu) v) hnz Dlaw hLaw hDpath (hAnalytic z L hG0 Dlaw hLaw hDtrue) (s:ℝ) hs hsUpper
    let f := actualMetricAffineHomeomorph o L
    have hf0 : f.symm o=0 := by
      apply f.injective
      rw [f.apply_symm_apply]
      change o=o+L 0
      simp
    have hopen : IsOpen (f.symm ⁻¹' ball (0:E) (r/2)) := isOpen_ball.preimage f.symm.continuous
    have ho' : o∈f.symm ⁻¹' ball (0:E) (r/2) := by
      change f.symm o∈ball (0:E) (r/2)
      rw [hf0]
      exact mem_ball_self (half_pos hr)
    obtain ⟨q,hq,hqsub⟩ := Metric.isOpen_iff.mp hopen o ho'
    obtain ⟨C,hCz,hCc,hCs,hCG,hCr,hzC⟩ := exists_small_shiftedIntrinsicMetricCollar_of_positive_pullback
      (half_pos hq) (chartAt E z).open_target ho (Subset.rfl) (G z) (hG z).continuousOn hp (hpull z)
    refine ⟨C,hzC,hCs,?_,L,r,hr,Dlaw,hLaw,?_,?_,hLocal⟩
    · rw [hCz]; exact hCc
    · rw [hCz,hCc]
      rintro x ⟨y,hy,rfl⟩
      exact ball_subset_closedBall (hqsub ((closedBall_subset_ball (hCr.trans_lt (half_lt_self hq))) hy))
    · rw [hCz]
      intro x y hx hy
      exact hDtrue (x,y) (hballU (closedBall_subset_ball (half_lt_self hr) hx))
        (hballU (closedBall_subset_ball (half_lt_self hr) hy))
  obtain ⟨C,hPC,S,T,hS,hT,hSc,hTc,hsep,hSK,hTK,μ,ν,hμ,hν,hFμ,hFν,hμS,hνT⟩ :=
    exists_actual_intrinsic_compact_coordinate_pair_at_exponent laws.1 laws.2.1 laws.2.2 cover P hcoverP d hd b s hspos K hK hsdim
  letI : IsProbabilityMeasure μ := hμ
  letI : IsProbabilityMeasure ν := hν
  obtain ⟨hCs,hCc,L,r,hr,Dlaw,hLaw,hCr,hEq,hlocal⟩ := hPC
  let o := chartAt E C.z C.z
  let f := actualMetricAffineHomeomorph o L
  let S' := f.symm '' S
  let T' := f.symm '' T
  let μ' := μ.map f.symm
  let ν' := ν.map f.symm
  letI : IsProbabilityMeasure μ' := isProbabilityMeasure_map f.symm.continuous.measurable.aemeasurable
  letI : IsProbabilityMeasure ν' := isProbabilityMeasure_map f.symm.continuous.measurable.aemeasurable
  have hSsub : S'⊆closedBall 0 (r/2) := (image_mono hSc).trans hCr
  have hTsub : T'⊆closedBall 0 (r/2) := (image_mono hTc).trans hCr
  have hS'm : MeasurableSet S' := (hS.image f.symm.continuous).measurableSet
  have hT'm : MeasurableSet T' := (hT.image f.symm.continuous).measurableSet
  have hμ'S : μ' S'ᶜ=0 := map_homeomorph_image_support μ S hS.measurableSet hμS f.symm
  have hν'T : ν' T'ᶜ=0 := map_homeomorph_image_support ν T hT.measurableSet hνT f.symm
  let R := S'×ˢT'
  have hRfull : (μ'.prod ν') Rᶜ=0 := Measure.measure_prod_compl_eq_zero hμ'S hν'T
  have hRm : MeasurableSet R := hS'm.prod hT'm
  have hRm1 : (μ'.prod ν') R=1 := by
    have hh := measure_add_measure_compl (μ:=μ'.prod ν') hRm
    rw [hRfull,add_zero,measure_univ] at hh
    exact hh
  have hRpos : 0 < (μ'.prod ν') R := by rw [hRm1]; exact zero_lt_one
  have hRsub : R⊆{p : E×E | p∈ball (0:E×E) r ∧ p.1≠p.2} := by
    intro p hp
    have hx : p.1∈ball (0:E) r := closedBall_subset_ball (half_lt_self hr) (hSsub hp.1)
    have hy : p.2∈ball (0:E) r := closedBall_subset_ball (half_lt_self hr) (hTsub hp.2)
    refine ⟨by simpa [mem_ball,Prod.norm_def,max_lt_iff] using And.intro hx hy,?_⟩
    obtain ⟨x,hx,hx'⟩ := hp.1
    obtain ⟨y,hy,hy'⟩ := hp.2
    obtain ⟨η,hη,hsep'⟩ := hsep
    intro he
    have heq : x=y := f.symm.injective (hx'.trans (he.trans hy'.symm))
    have hh := hsep' x hx y hy
    rw [heq,dist_self] at hh
    linarith
  obtain ⟨Γ,hΓ,hΓm,hΓpos,hΓac⟩ := hlocal μ' ν'
    (actualAffineOriginalLaw_frostman μ hFμ o L) (actualAffineOriginalLaw_frostman ν hFν o L) R hRm hRsub hRpos
  refine measure_pos_of_restrict_map_absolutelyContinuous hLaw ?_ hΓpos hΓac
  intro p hp
  have hpR := hΓ hp
  have heq := hEq p.1 p.2 (hSsub hpR.1) (hTsub hpR.2)
  obtain ⟨x,hx,hx'⟩ := hpR.1
  obtain ⟨y,hy,hy'⟩ := hpR.2
  have h₁ : o+L p.1=x := by rw [←hx']; exact f.apply_symm_apply _
  have h₂ : o+L p.2=y := by rw [←hy']; exact f.apply_symm_apply _
  rw [h₁,h₂] at heq
  exact mem_distanceImage.mpr ⟨_,hTK (mem_image_of_mem _ hy),_,hSK (mem_image_of_mem _ hx),heq.symm⟩
end
end Falconer
