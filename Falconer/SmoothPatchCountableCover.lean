import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Tactic

/-! Countable compact rectangular localization of an arbitrary good-pair locus.
The good locus need not be open: local certificates live on closed rectangular
neighborhoods, and their interiors supply the Lindelöf reduction. -/

open Set Metric MeasureTheory
open scoped ENNReal
namespace Falconer

variable {X Y Z : Type*}
  [MetricSpace X] [MetricSpace Y] [SecondCountableTopology X]
  [SecondCountableTopology Y]

/-- Extract countably many closed rectangular certificates from pointwise local
certificates, without requiring the good locus itself to be open. -/
theorem smoothPatch_countable_rectangles
    (S : Set (X × Y)) (P : Set X → Set Y → Prop)
    (hlocal : ∀ p ∈ S, ∃ r > 0, P (closedBall p.1 r) (closedBall p.2 r)) :
    ∃ I : Set ((X × Y) × ℝ), I.Countable ∧
      (∀ i ∈ I, 0 < i.2 ∧ P (closedBall i.1.1 i.2) (closedBall i.1.2 i.2)) ∧
      S ⊆ ⋃ i ∈ I, ball i.1.1 i.2 ×ˢ ball i.1.2 i.2 := by
  let J := {i : (X × Y) × ℝ // 0 < i.2 ∧
    P (closedBall i.1.1 i.2) (closedBall i.1.2 i.2)}
  obtain ⟨T,hTc,hT⟩ := TopologicalSpace.isOpen_iUnion_countable
    (fun i : J => ball i.1.1.1 i.1.2 ×ˢ ball i.1.1.2 i.1.2)
    (fun _ => isOpen_ball.prod isOpen_ball)
  refine ⟨Subtype.val '' T, hTc.image _, ?_, ?_⟩
  · rintro i ⟨j,_,rfl⟩
    exact j.property
  · intro p hp
    obtain ⟨r,hr,hp'⟩ := hlocal p hp
    let j : J := ⟨(p,r),hr,hp'⟩
    have hm : p ∈ ⋃ i : J, ball i.1.1.1 i.1.2 ×ˢ ball i.1.1.2 i.1.2 :=
      mem_iUnion.mpr ⟨j, mem_ball_self hr, mem_ball_self hr⟩
    rw [← hT] at hm
    obtain ⟨i,hi⟩ := mem_iUnion.mp hm
    obtain ⟨hiT,hip⟩ := mem_iUnion.mp hi
    exact mem_iUnion.mpr ⟨i.1, mem_iUnion.mpr ⟨⟨i,hiT,rfl⟩,hip⟩⟩

variable [MeasurableSpace X] [MeasurableSpace Y]
  [MeasurableSpace Z]

/-- The rectangular localization can be made in the original product law:
no renormalization of the restricted factors or disjointness of boxes is
needed. It covers the restricted good locus even if the complement has
positive mass. -/
theorem smoothPatch_rectangles_map_ac_on_locus
    (μ : Measure X) (ν : Measure Y) [SFinite μ] [SFinite ν]
    (D : X × Y → Z) (hD : Measurable D) (ω : Measure Z)
    (S : Set (X × Y))
    (hLocal : ∀ p ∈ S, ∃ r > 0,
      ((μ.restrict (closedBall p.1 r)).prod
        (ν.restrict (closedBall p.2 r))).map D ≪ ω) :
    ((μ.prod ν).restrict S).map D ≪ ω := by
  obtain ⟨I,hIc,hI,hcover⟩ := smoothPatch_countable_rectangles S
    (fun A B => ((μ.restrict A).prod (ν.restrict B)).map D ≪ ω) hLocal
  refine Measure.AbsolutelyContinuous.mk ?_
  intro t ht hzero
  rw [Measure.map_apply hD ht, Measure.restrict_apply (hD ht)]
  letI : Countable I := hIc.to_subtype
  have hnull (i : I) : (μ.prod ν) ((D ⁻¹' t) ∩
      (closedBall i.1.1.1 i.1.2 ×ˢ closedBall i.1.1.2 i.1.2)) = 0 := by
    have h := (hI i.1 i.2).2 hzero
    rw [Measure.prod_restrict, Measure.map_apply hD ht,
      Measure.restrict_apply (hD ht)] at h
    exact h
  refine measure_mono_null ?_ (measure_iUnion_null hnull)
  intro p hp
  obtain ⟨i,hi⟩ := mem_iUnion.mp (hcover hp.2)
  obtain ⟨hiI,hip⟩ := mem_iUnion.mp hi
  exact mem_iUnion.mpr ⟨⟨i,hiI⟩,hp.1,ball_subset_closedBall hip.1,ball_subset_closedBall hip.2⟩

/-- Positive original mass in a locus with compact local certificates gives
a positive rectangular localization, not merely positive mass of a new
conditioned or modified law. Each of the two original marginal balls has
positive mass, and the chosen certificate remains valid. -/
theorem smoothPatch_positive_compact_rectangle [ProperSpace X] [ProperSpace Y]
    (μ : Measure X) (ν : Measure Y) [SFinite μ] [SFinite ν]
    (S : Set (X × Y)) (hS : 0 < (μ.prod ν) S)
    (P : Set X → Set Y → Prop)
    (hLocal : ∀ p ∈ S, ∃ r > 0, P (closedBall p.1 r) (closedBall p.2 r)) :
    ∃ p : X × Y, ∃ r > 0, P (closedBall p.1 r) (closedBall p.2 r) ∧
      IsCompact (closedBall p.1 r) ∧ IsCompact (closedBall p.2 r) ∧
      0 < (μ.prod ν) (S ∩ (closedBall p.1 r ×ˢ closedBall p.2 r)) ∧
      0 < μ (closedBall p.1 r) ∧ 0 < ν (closedBall p.2 r) := by
  obtain ⟨I,hIc,hI,hcover⟩ := smoothPatch_countable_rectangles S P hLocal
  letI : Countable I := hIc.to_subtype
  have hpos : ∃ i : I, 0 < (μ.prod ν) (S ∩
        (closedBall i.1.1.1 i.1.2 ×ˢ closedBall i.1.1.2 i.1.2)) := by
    by_contra! hn
    have hh (i : I) : (μ.prod ν) (S ∩
        (closedBall i.1.1.1 i.1.2 ×ˢ closedBall i.1.1.2 i.1.2)) = 0 :=
      nonpos_iff_eq_zero.mp (hn i)
    apply (not_le_of_gt hS)
    have hs : S ⊆ ⋃ i : I, S ∩
        (closedBall i.1.1.1 i.1.2 ×ˢ closedBall i.1.1.2 i.1.2) := by
      intro p hp
      obtain ⟨i,hi⟩ := mem_iUnion.mp (hcover hp)
      obtain ⟨hiI,hip⟩ := mem_iUnion.mp hi
      exact mem_iUnion.mpr ⟨⟨i,hiI⟩,hp,ball_subset_closedBall hip.1,ball_subset_closedBall hip.2⟩
    exact le_of_eq (measure_mono_null hs (measure_iUnion_null hh))
  obtain ⟨i,hi⟩ := hpos
  have hp := hi.trans_le (measure_mono inter_subset_right)
  rw [Measure.prod_prod] at hp
  obtain ⟨hμ,hν⟩ := ENNReal.mul_pos_iff.mp hp
  exact ⟨i.1.1,i.1.2,(hI i.1 i.2).1,(hI i.1 i.2).2,
    isCompact_closedBall _ _,isCompact_closedBall _ _,hi,hμ,hν⟩

/-- The exact distance/phase measure obtained after transporting both original
marginals by measurable chart maps. In particular no Jacobian weights are
introduced in the pushforward of singular measures. -/
theorem smoothPatch_chart_product_pushforward
    {U V : Type*} [MeasurableSpace U] [MeasurableSpace V]
    (α : Measure U) (β : Measure V) [SFinite α] [SFinite β]
    (ψ : U → X) (χ : V → Y) (hψ : Measurable ψ) (hχ : Measurable χ)
    (D : X × Y → Z) (hD : Measurable D) :
    ((α.map ψ).prod (β.map χ)).map D =
      (α.prod β).map (fun p : U × V => D (ψ p.1,χ p.2)) := by
  rw [Measure.map_prod_map _ _ hψ hχ, Measure.map_map hD (hψ.prodMap hχ)]
  rfl

/-- The original rectangular law transports exactly through measurable inverse
chart maps. The inverse equations need hold only on the selected measurable
supports; no global chart isomorphism is required. -/
theorem smoothPatch_original_chart_law
    {U V : Type*} [MeasurableSpace U] [MeasurableSpace V]
    (μ : Measure X) (ν : Measure Y) [SFinite μ] [SFinite ν]
    (A : Set X) (B : Set Y) (hA : MeasurableSet A) (hB : MeasurableSet B)
    (ψ : U → X) (χ : V → Y) (a : X → U) (b : Y → V)
    (hψ : Measurable ψ) (hχ : Measurable χ) (ha : Measurable a) (hb : Measurable b)
    (hia : ∀ x ∈ A, ψ (a x) = x) (hib : ∀ y ∈ B, χ (b y) = y)
    (D : X × Y → Z) (hD : Measurable D) :
    ((μ.prod ν).restrict (A ×ˢ B)).map D =
      (((μ.restrict A).map a).prod ((ν.restrict B).map b)).map
        (fun p : U × V => D (ψ p.1, χ p.2)) := by
  rw [← smoothPatch_chart_product_pushforward _ _ ψ χ hψ hχ D hD,
    Measure.map_map hψ ha, Measure.map_map hχ hb]
  have hx : (μ.restrict A).map (ψ ∘ a) = μ.restrict A := by
    calc
      _ = (μ.restrict A).map id := by
        apply Measure.map_congr
        filter_upwards [ae_restrict_mem hA] with x hx
        exact hia x hx
      _ = _ := Measure.map_id
  have hy : (ν.restrict B).map (χ ∘ b) = ν.restrict B := by
    calc
      _ = (ν.restrict B).map id := by
        apply Measure.map_congr
        filter_upwards [ae_restrict_mem hB] with y hy
        exact hib y hy
      _ = _ := Measure.map_id
  rw [hx,hy,Measure.prod_restrict]

/-- Distinct chart anchor images admit uniformly separated compact subchart
images. The separation is at least half of the original anchor distance. -/
theorem smoothPatch_compact_chart_separation
    [ProperSpace X] [ProperSpace Y] {M : Type*} [MetricSpace M]
    (ψ : X → M) (χ : Y → M) (x : X) (y : Y) (R : ℝ) (hR : 0 < R)
    (hψ : ContinuousOn ψ (ball x R)) (hχ : ContinuousOn χ (ball y R))
    (hne : ψ x ≠ χ y) :
    ∃ r > 0, r < R ∧ IsCompact (ψ '' closedBall x r) ∧
      IsCompact (χ '' closedBall y r) ∧
      ∀ u ∈ ψ '' closedBall x r, ∀ v ∈ χ '' closedBall y r,
        dist (ψ x) (χ y) / 2 ≤ dist u v := by
  have hd : 0 < dist (ψ x) (χ y) := dist_pos.mpr hne
  have h1 := (hψ.continuousAt (ball_mem_nhds x hR)).eventually_mem
    (ball_mem_nhds (ψ x) (show 0 < dist (ψ x) (χ y) / 4 by positivity))
  have h2 := (hχ.continuousAt (ball_mem_nhds y hR)).eventually_mem
    (ball_mem_nhds (χ y) (show 0 < dist (ψ x) (χ y) / 4 by positivity))
  obtain ⟨a,ha,ha'⟩ := Metric.mem_nhds_iff.mp h1
  obtain ⟨b,hb,hb'⟩ := Metric.mem_nhds_iff.mp h2
  let r := min (min a b) R / 2
  have hr : 0 < r := half_pos (lt_min (lt_min ha hb) hR)
  have hra : r < a := lt_of_lt_of_le (half_lt_self (lt_min (lt_min ha hb) hR))
      ((min_le_left _ _).trans (min_le_left _ _))
  have hrb : r < b := lt_of_lt_of_le (half_lt_self (lt_min (lt_min ha hb) hR))
      ((min_le_left _ _).trans (min_le_right _ _))
  have hrR : r < R := lt_of_lt_of_le (half_lt_self (lt_min (lt_min ha hb) hR))
      (min_le_right _ _)
  refine ⟨r,hr,hrR,(isCompact_closedBall _ _).image_of_continuousOn
    (hψ.mono (closedBall_subset_ball hrR)),
    (isCompact_closedBall _ _).image_of_continuousOn
    (hχ.mono (closedBall_subset_ball hrR)),?_⟩
  rintro _ ⟨u,hu,rfl⟩ _ ⟨v,hv,rfl⟩
  have hux : dist (ψ u) (ψ x) < dist (ψ x) (χ y) / 4 :=
    ha' (closedBall_subset_ball hra hu)
  have hvy : dist (χ v) (χ y) < dist (ψ x) (χ y) / 4 :=
    hb' (closedBall_subset_ball hrb hv)
  have h := dist_triangle (ψ x) (ψ u) (χ y)
  have h' := dist_triangle (ψ u) (χ v) (χ y)
  rw [dist_comm (ψ x) (ψ u)] at h
  linarith

/-- A countable cover of the actual injective locus of a continuous mixed
derivative field, with a frozen injective anchor and uniform perturbation
bound on each closed rectangle. The local rank need not hold everywhere. -/
theorem smoothPatch_countable_frozen_rank
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (T : Set (X × Y)) (hT : IsOpen T)
    (A : X × Y → E →L[ℝ] F) (hA : ContinuousOn A T)
    (S : Set (X × Y)) (hS : S ⊆ T)
    (hRank : ∀ p ∈ S, Function.Injective (A p)) :
    ∃ I : Set ((X × Y) × ℝ), I.Countable ∧
      (∀ i ∈ I, 0 < i.2 ∧
        (closedBall i.1.1 i.2 ×ˢ closedBall i.1.2 i.2) ⊆ T ∧
        ∃ q ∈ S, ∃ m > 0, (∀ v, m * ‖v‖ ≤ ‖A q v‖) ∧
          ∀ p ∈ closedBall i.1.1 i.2 ×ˢ closedBall i.1.2 i.2,
            ‖A p - A q‖ ≤ m / 2) ∧
      S ⊆ ⋃ i ∈ I, ball i.1.1 i.2 ×ˢ ball i.1.2 i.2 := by
  apply smoothPatch_countable_rectangles S (fun C D =>
    C ×ˢ D ⊆ T ∧ ∃ q ∈ S, ∃ m > 0, (∀ v, m * ‖v‖ ≤ ‖A q v‖) ∧
      ∀ p ∈ C ×ˢ D, ‖A p - A q‖ ≤ m / 2)
  intro p hp
  obtain ⟨K,hK,hanti⟩ := ((A p).toLinearMap.injective_iff_antilipschitz).mp (hRank p hp)
  let m : ℝ := (K : ℝ)⁻¹
  have hm : 0 < m := inv_pos.mpr (by exact_mod_cast hK)
  have hl (v : E) : m * ‖v‖ ≤ ‖A p v‖ := by
    have hh := hanti.mul_le_dist v 0
    simpa [m,dist_eq_norm] using hh
  have hcont := hA.continuousAt (hT.mem_nhds (hS hp))
  obtain ⟨a,ha,ha'⟩ := Metric.continuousAt_iff.mp hcont (m / 2) (half_pos hm)
  obtain ⟨b,hb,hb'⟩ := Metric.mem_nhds_iff.mp (hT.mem_nhds (hS hp))
  let r := min a b / 2
  have hr : 0 < r := half_pos (lt_min ha hb)
  have hra : r < a := (half_lt_self (lt_min ha hb)).trans_le (min_le_left _ _)
  have hrb : r < b := (half_lt_self (lt_min ha hb)).trans_le (min_le_right _ _)
  have hbnd (q : X × Y) (hq : q ∈ closedBall p.1 r ×ˢ closedBall p.2 r) :
      dist q p ≤ r := by
    rw [Prod.dist_eq,max_le_iff]
    exact ⟨mem_closedBall.mp hq.1,mem_closedBall.mp hq.2⟩
  refine ⟨r,hr,fun q hq => hb' (mem_ball.mpr ((hbnd q hq).trans_lt hrb)),
    p,hp,m,hm,hl,?_⟩
  intro q hq
  have hh := ha' ((hbnd q hq).trans_lt hra)
  simpa only [dist_eq_norm] using hh.le

end Falconer
