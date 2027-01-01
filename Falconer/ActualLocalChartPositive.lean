import Falconer.StrictReduction
import Falconer.FrostmanEuclidean
import Falconer.SmoothPatchChartFrostman
import Falconer.ActualChargedTransfer

open Set MeasureTheory
open scoped ENNReal NNReal
namespace Falconer
noncomputable section
variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [SecondCountableTopology X]

/-- Only one positive relation in one separated positive-mass pair is
needed for the compact distance-set theorem, rather than AC on every
entire pair of patches. The actual original metric is retained. -/
theorem exists_positive_separated_compact_pair {E : Set X}
    (hE : IsCompact E) (μ : Measure X) [IsFiniteMeasure μ] [NoAtoms μ]
    (hμ : 0<μ E) :
    ∃ S T : Set X, IsCompact S ∧ IsCompact T ∧ S⊆E ∧ T⊆E ∧
      UniformlySeparated S T ∧ 0<μ S ∧ 0<μ T := by
  obtain ⟨C,hC,hCD,hcover⟩ := countable_offDiagonal_rectangles E E
  letI := hC.toEncodable
  let P : Set (X×X) := E×ˢE
  let S (p:C) := E∩Metric.closedBall p.val.1 (dist p.val.1 p.val.2/4)
  let T (p:C) := E∩Metric.closedBall p.val.2 (dist p.val.1 p.val.2/4)
  let R (p:C) := S p×ˢT p
  have hP : 0<(μ.prod μ) P := by
    change 0<(μ.prod μ) (E×ˢE)
    rw [Measure.prod_prod]
    exact ENNReal.mul_pos_iff.mpr ⟨hμ,hμ⟩
  have hsub : P⊆(⋃ p,R p)∪{p : X×X | p.1=p.2} := by
    intro p hp
    by_cases he:p.1=p.2
    · exact Or.inr he
    · have H := hcover.le (show p∈{q∈E×ˢE | q.1≠q.2} from ⟨hp,he⟩)
      obtain ⟨q,hq⟩ := mem_iUnion.mp H
      obtain ⟨hqC,hqR⟩ := mem_iUnion.mp hq
      exact Or.inl (mem_iUnion.mpr ⟨⟨q,hqC⟩,hqR⟩)
  obtain ⟨p,hp⟩ : ∃ p:C,0<(μ.prod μ) (R p) := by
    by_contra hn
    push_neg at hn
    have hz : (μ.prod μ) (⋃ p,R p)=0 :=
      measure_iUnion_null (fun p=>nonpos_iff_eq_zero.mp (hn p))
    have hzero := measure_union_null hz (prod_diagonal_null_of_noAtoms μ μ)
    exact hP.not_le ((measure_mono hsub).trans_eq hzero)
  have hp' : 0<μ (S p)*μ (T p) := by
    simpa only [R,Measure.prod_prod] using hp
  obtain ⟨hpS,hpT⟩ := ENNReal.mul_pos_iff.mp hp'
  refine ⟨S p,T p,hE.inter_right Metric.isClosed_closedBall,
    hE.inter_right Metric.isClosed_closedBall,inter_subset_left,inter_subset_left,?_,hpS,hpT⟩
  refine ⟨dist p.val.1 p.val.2/2,half_pos (dist_pos.mpr (hCD p.property).2),?_⟩
  intro x hx y hy
  exact half_dist_le_dist_of_mem_closedBalls hx.2 hy.2

theorem positive_distance_of_one_prepared_relation {E : Set X}
    (hE : IsCompact E) (μ : Measure X) [IsFiniteMeasure μ] {s : ℝ}
    (hs : 0<s) (hF : FrostmanBound μ s) (hμ : 0<μ E)
    (hprepared : ∀ S T : Set X, IsCompact S → IsCompact T → S⊆E → T⊆E →
      UniformlySeparated S T → 0<μ S → 0<μ T →
      ∃ Γ : Set (X×X), Γ⊆S×ˢT ∧ 0<(μ.prod μ) Γ ∧
        ((μ.prod μ).restrict Γ).map (fun p:X×X=>dist p.1 p.2)≪volume) :
    0<volume (distanceImage E E) := by
  letI : NoAtoms μ := hF.noAtoms hs
  obtain ⟨S,T,hS,hT,hSE,hTE,hsep,hμS,hμT⟩ :=
    exists_positive_separated_compact_pair hE μ hμ
  obtain ⟨Γ,hΓ,hmass,hAC⟩ := hprepared S T hS hT hSE hTE hsep hμS hμT
  exact volume_metricDistanceSet_pos_of_relation (μ:=μ) (ν:=μ)
    (R:=Γ) (hΓ.trans (Set.prod_mono hSE hTE)) hmass hAC

/-- Exact local chart transport supplies Frostman existence on a
compact metric patch from the already verified Euclidean Frostman
theorem, for an inverse pair with the two metric Lipschitz bounds. -/
theorem exists_frostman_metric_compact_from_chart
    {d : ℕ} {K : Set X} (hK : IsCompact K) {s : ℝ≥0} (hs : ↑s<dimH K)
    (χ : X→EuclideanSpace ℝ (Fin d)) (ψ : EuclideanSpace ℝ (Fin d)→X)
    (hχ : Measurable χ) (hψ : Measurable ψ) (hc : ContinuousOn χ K)
    (hInv : ∀ x∈K, ψ (χ x)=x)
    (L L' : ℝ≥0) (hL : 0<L) (hL' : 0<L')
    (hLip : LipschitzOnWith L χ K) (hLip' : LipschitzOnWith L' ψ (χ '' K)) :
    ∃ μ : Measure X, IsFiniteMeasure μ ∧ FrostmanBound μ s ∧ 0<μ K := by
  have hC := hK.image_of_continuousOn hc
  have hi : ψ '' (χ '' K)=K := by
    ext x
    constructor
    · rintro ⟨u,⟨y,hy,rfl⟩,rfl⟩
      simpa [hInv y hy] using hy
    · intro hx
      exact ⟨χ x,⟨x,hx,rfl⟩,hInv x hx⟩
  have hdim : dimH K≤dimH (χ '' K) := by
    calc
      dimH K = dimH (ψ '' (χ '' K)) := by rw [hi]
      _ ≤ _ := _root_.LipschitzOnWith.dimH_image_le hLip'
  obtain ⟨ν,hν,hF⟩ := exists_frostman_probability_compact_euclidean hC (hs.trans_le hdim)
  let m := (ν:Measure (EuclideanSpace ℝ (Fin d)))
  let μ := (m.restrict (χ '' K)).map ψ
  have hIm : ∀ u∈χ '' K, χ (ψ u)=u := by
    rintro u ⟨x,hx,rfl⟩
    rw [hInv x hx]
  have hmap : MapsTo ψ (χ '' K) K := by
    intro u hu
    rw [←hi]
    exact mem_image_of_mem ψ hu
  have hF' : FrostmanBound μ s := hF.chart_restrict_map (χ '' K) K χ ψ hψ hmap hIm
      (L:ℝ) (by exact_mod_cast hL) (fun x hx y hy=>hLip.dist_le_mul x hx y hy)
  have hmass : μ K=1 := by
    change ((m.restrict (χ '' K)).map ψ) K=1
    rw [Measure.map_apply hψ hK.measurableSet,Measure.restrict_apply (hψ hK.measurableSet)]
    have he : ψ ⁻¹' K ∩ χ '' K=χ '' K := inter_eq_right.mpr hmap
    rw [he]
    have H := measure_add_measure_compl (μ:=m) hC.measurableSet
    change m (χ '' K)+m (χ '' K)ᶜ=m univ at H
    rw [show m (χ '' K)ᶜ=0 from hν,add_zero,measure_univ] at H
    exact H
  haveI : IsFiniteMeasure μ := by dsimp [μ]; infer_instance
  exact ⟨μ,inferInstance,hF',by rw [hmass]; norm_num⟩

/-- A local compact metric chart and one positive prepared relation
per positive separated pair suffice for the strict global distance
set conclusion. Frostman existence and compact localization are
proved and no longer independent premises. What remains is the
actual prepared-relation assertion, not this conditional reduction. -/
theorem strict_compact_falconer_of_prepared_metric_charts
    (d : ℕ) (hd : 2≤d) {E : Set X} (hE : IsCompact E)
    (hDim : (d:ℝ≥0∞)/2<dimH E)
    (hlocal : ∀ x:X,∃ ρ>0,
      ∃ χ : X→EuclideanSpace ℝ (Fin d), ∃ ψ : EuclideanSpace ℝ (Fin d)→X,
      Measurable χ ∧ Measurable ψ ∧
      ContinuousOn χ (Metric.closedBall x ρ) ∧
      (∀ y∈Metric.closedBall x ρ, ψ (χ y)=y) ∧
      (∃ L>0, ∃ L'>0, LipschitzOnWith L χ (Metric.closedBall x ρ) ∧
        LipschitzOnWith L' ψ (χ '' Metric.closedBall x ρ)) ∧
      (∀ (s:ℝ) (μ : Measure X), (d:ℝ)/2<s→IsFiniteMeasure μ→FrostmanBound μ s→
        ∀ S T : Set X, IsCompact S→IsCompact T→S⊆Metric.closedBall x ρ→
        T⊆Metric.closedBall x ρ→UniformlySeparated S T→0<μ S→0<μ T→
        ∃ Γ : Set (X×X), Γ⊆S×ˢT ∧ 0<(μ.prod μ) Γ ∧
          ((μ.prod μ).restrict Γ).map (fun p:X×X=>dist p.1 p.2)≪volume)) :
    0<volume (distanceImage E E) := by
  refine distanceImage_volume_pos_of_local hE hDim ?_
  intro x
  obtain ⟨ρ,hρ,χ,ψ,hχ,hψ,hcont,hInv,⟨L,hL,L',hL',hLip,hLip'⟩,hprepared⟩ := hlocal x
  refine ⟨ρ,hρ,?_⟩
  intro K hK hKB hdim
  obtain ⟨s,hs,hsdim⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hdim
  have hs' : (d:ℝ)/2<(s:ℝ) := by
    have H : (((d:ℝ≥0)/2:ℝ≥0):ℝ≥0∞)<(s:ℝ≥0∞) := by
      simpa only [ENNReal.coe_div (by norm_num : (2:ℝ≥0)≠0),ENNReal.coe_natCast,ENNReal.coe_ofNat] using hs
    have J : (d:ℝ≥0)/2<s := ENNReal.coe_lt_coe.mp H
    have J' : (((d:ℝ≥0)/2:ℝ≥0):ℝ)<(s:ℝ) := NNReal.coe_lt_coe.mpr J
    simpa only [NNReal.coe_div,NNReal.coe_natCast,NNReal.coe_ofNat] using J'
  obtain ⟨μ,hfinite,hF,hμ⟩ := exists_frostman_metric_compact_from_chart hK hsdim χ ψ hχ hψ
    (hcont.mono hKB) (fun y hy=>hInv y (hKB hy)) L L' hL hL'
    (hLip.mono hKB) (hLip'.mono (image_mono hKB))
  letI : IsFiniteMeasure μ := hfinite
  have hdR : (2:ℝ)≤d := by exact_mod_cast hd
  have hpos : 0<(s:ℝ) := by linarith
  apply positive_distance_of_one_prepared_relation hK μ hpos hF hμ
  intro S T hS hT hSK hTK hsep hμS hμT
  exact hprepared s μ hs' hfinite hF S T hS hT (hSK.trans hKB) (hTK.trans hKB) hsep hμS hμT

end
end Falconer
