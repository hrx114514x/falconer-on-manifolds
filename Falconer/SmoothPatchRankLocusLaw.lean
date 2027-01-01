import Falconer.SmoothPatchCountableCover
import Falconer.SmoothPatchUnequalTangentActual
import Falconer.SmoothPatchChargedEndpoint
import Falconer.MeasureEndpoint

/-! Local patch certificates are assembled on the original product law.
Null exceptional pairs are removed without requiring a measurable choice
of rank minors. A positive compact local law is normalized only after
its genuine shell estimate is established. -/

open Set Metric MeasureTheory Filter
open scoped ENNReal Topology NNReal ContDiff
namespace Falconer

variable {X Y Z : Type*}
  [MetricSpace X] [MetricSpace Y]
  [SecondCountableTopology X] [SecondCountableTopology Y]

/-- Given open cutoff plateaus around an anchor, all sufficiently small
closed product balls lie inside the plateaus. This provides room for
the cutoff supports without differentiating restriction indicators. -/
theorem smoothPatch_plateau_closed_rectangle
    (p : X × Y) (U : Set X) (V : Set Y)
    (hU : IsOpen U) (hV : IsOpen V)
    (hpU : p.1 ∈ U) (hpV : p.2 ∈ V) :
    ∃ r > 0, closedBall p.1 r ⊆ U ∧ closedBall p.2 r ⊆ V ∧
      closure (ball p.1 r) ⊆ U ∧ closure (ball p.2 r) ⊆ V := by
  obtain ⟨a,ha,haU⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds hpU)
  obtain ⟨b,hb,hbV⟩ := Metric.mem_nhds_iff.mp (hV.mem_nhds hpV)
  let r := min a b / 2
  have hr : 0 < r := half_pos (lt_min ha hb)
  have hra : r < a := (half_lt_self (lt_min ha hb)).trans_le (min_le_left _ _)
  have hrb : r < b := (half_lt_self (lt_min ha hb)).trans_le (min_le_right _ _)
  have h₁ := (closedBall_subset_ball hra).trans haU
  have h₂ := (closedBall_subset_ball hrb).trans hbV
  exact ⟨r,hr,h₁,h₂,(closure_minimal ball_subset_closedBall isClosed_closedBall).trans h₁,
    (closure_minimal ball_subset_closedBall isClosed_closedBall).trans h₂⟩

/-- Countably many compact smaller rectangles cover even a nonopen locus,
with their closed balls inside the open local cutoff plateaus on which
the local certificate applies. -/
theorem smoothPatch_countable_plateau_rectangles [ProperSpace X] [ProperSpace Y]
    (S : Set (X × Y)) (P : Set X → Set Y → Prop)
    (hlocal : ∀ p ∈ S, ∃ U V, IsOpen U ∧ IsOpen V ∧ p.1 ∈ U ∧ p.2 ∈ V ∧
      ∀ C D, C ⊆ U → D ⊆ V → P C D) :
    ∃ I : Set ((X × Y) × ℝ), I.Countable ∧
      (∀ i ∈ I, 0 < i.2 ∧ IsCompact (closedBall i.1.1 i.2) ∧
        IsCompact (closedBall i.1.2 i.2) ∧
        ∃ U V, IsOpen U ∧ IsOpen V ∧
          closedBall i.1.1 i.2 ⊆ U ∧ closedBall i.1.2 i.2 ⊆ V ∧
          closure (ball i.1.1 i.2) ⊆ U ∧ closure (ball i.1.2 i.2) ⊆ V ∧
          P (closedBall i.1.1 i.2) (closedBall i.1.2 i.2)) ∧
      S ⊆ ⋃ i ∈ I, ball i.1.1 i.2 ×ˢ ball i.1.2 i.2 := by
  have hloc : ∀ p ∈ S, ∃ r > 0,
      IsCompact (closedBall p.1 r) ∧ IsCompact (closedBall p.2 r) ∧
      ∃ U V, IsOpen U ∧ IsOpen V ∧
        closedBall p.1 r ⊆ U ∧ closedBall p.2 r ⊆ V ∧
        P (closedBall p.1 r) (closedBall p.2 r) := by
    intro p hp
    obtain ⟨U,V,hU,hV,hpU,hpV,hP⟩ := hlocal p hp
    obtain ⟨r,hr,hCU,hDV,_,_⟩ := smoothPatch_plateau_closed_rectangle p U V hU hV hpU hpV
    exact ⟨r,hr,isCompact_closedBall _ _,isCompact_closedBall _ _,U,V,hU,hV,hCU,hDV,
      hP _ _ hCU hDV⟩
  obtain ⟨I,hIc,hI,hcov⟩ := smoothPatch_countable_rectangles S
    (fun C D => IsCompact C ∧ IsCompact D ∧ ∃ U V, IsOpen U ∧ IsOpen V ∧
      C ⊆ U ∧ D ⊆ V ∧ P C D) hloc
  refine ⟨I,hIc,?_,hcov⟩
  intro i hi
  obtain ⟨hr,hC,hD,U,V,hU,hV,hCU,hDV,hp⟩ := hI i hi
  exact ⟨hr,hC,hD,U,V,hU,hV,hCU,hDV,
    (closure_minimal ball_subset_closedBall isClosed_closedBall).trans hCU,
    (closure_minimal ball_subset_closedBall isClosed_closedBall).trans hDV,hp⟩

variable [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]

/-- A subset of a localized good locus inherits absolute continuity by
domination of the pushforward, with no disjointization or normalization. -/
theorem smoothPatch_subset_locus_map_ac
    (μ : Measure X) (ν : Measure Y) [SFinite μ] [SFinite ν]
    (F : X × Y → Z) (hF : Measurable F) (η : Measure Z)
    (A S : Set (X × Y)) (hAS : A ⊆ S)
    (hlocal : ∀ p ∈ S, ∃ r > 0,
      ((μ.restrict (closedBall p.1 r)).prod
        (ν.restrict (closedBall p.2 r))).map F ≪ η) :
    ((μ.prod ν).restrict A).map F ≪ η := by
  exact (Measure.absolutelyContinuous_of_le
    (Measure.map_mono (Measure.restrict_mono_set _ hAS) hF)).trans
    (smoothPatch_rectangles_map_ac_on_locus μ ν F hF η S hlocal)

/-- If the original relation is covered by the transverse locus, the
full rank locus and an original-product-null exceptional locus,
the distance pushforward of the whole relation is AC. -/
theorem smoothPatch_rank_transverse_glue
    (μ : Measure X) (ν : Measure Y) [SFinite μ] [SFinite ν]
    (F : X × Y → Z) (hF : Measurable F) (η : Measure Z)
    (A T R B : Set (X × Y)) (hcover : A ⊆ T ∪ R ∪ B)
    (hB : (μ.prod ν) B = 0)
    (hT : ∀ p ∈ T, ∃ r > 0,
      ((μ.restrict (closedBall p.1 r)).prod
        (ν.restrict (closedBall p.2 r))).map F ≪ η)
    (hR : ∀ p ∈ R, ∃ r > 0,
      ((μ.restrict (closedBall p.1 r)).prod
        (ν.restrict (closedBall p.2 r))).map F ≪ η) :
    ((μ.prod ν).restrict A).map F ≪ η := by
  have ht := smoothPatch_rectangles_map_ac_on_locus μ ν F hF η T hT
  have hr := smoothPatch_rectangles_map_ac_on_locus μ ν F hF η R hR
  refine Measure.AbsolutelyContinuous.mk ?_
  intro s hs hzero
  have h₁ := ht hzero
  have h₂ := hr hzero
  rw [Measure.map_apply hF hs,Measure.restrict_apply (hF hs)] at h₁ h₂
  rw [Measure.map_apply hF hs,Measure.restrict_apply (hF hs)]
  exact measure_mono_null (show F ⁻¹' s ∩ A ⊆
      ((F ⁻¹' s ∩ T) ∪ (F ⁻¹' s ∩ R)) ∪ B from by
    rintro p ⟨hp,ha⟩
    rcases hcover ha with (ht | hr) | hb
    · exact Or.inl (Or.inl ⟨hp,ht⟩)
    · exact Or.inl (Or.inr ⟨hp,hr⟩)
    · exact Or.inr hb) (measure_union_null (measure_union_null h₁ h₂) hB)

/-- Scaling a finite real measure multiplies each squared Fourier shell
by the square of exactly the same scalar. The full localized law may
be normalized without transferring an estimate to arbitrary subrelations. -/
theorem smoothPatch_fourier_shell_smul
    (α : Measure ℝ) [IsFiniteMeasure α] (c : ℝ≥0∞) (hc : c ≠ ⊤)
    (J : Set ℝ) :
    (∫⁻ r in J, ‖spatialMeasureFourier (c • α) r‖ₑ^2) =
      c^2 * (∫⁻ r in J, ‖spatialMeasureFourier α r‖ₑ^2) := by
  have he (r : ℝ) : ‖spatialMeasureFourier (c • α) r‖ₑ =
      c * ‖spatialMeasureFourier α r‖ₑ := by
    unfold spatialMeasureFourier
    rw [integral_smul_measure, ← ofReal_norm_eq_enorm, norm_smul,
      Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg,
      ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hc,
      ofReal_norm_eq_enorm]
  simp_rw [he,mul_pow]
  exact lintegral_const_mul _ ((smoothPatch_realMeasureFourier_continuous α).measurable.enorm.pow_const 2)

/-- A nonzero finite absolutely continuous law on the compact distance
set becomes a probability by dividing by its own total mass. The
support and Fourier shell estimates are preserved with an exact constant. -/
theorem smoothPatch_normalize_compact_law
    (α : Measure ℝ) [IsFiniteMeasure α] (J : Set ℝ) (hJ : IsCompact J)
    (hpos : 0 < α univ) (hsupp : α Jᶜ = 0) (hac : α ≪ volume)
    (C : ℝ≥0∞) (γ : ℝ)
    (hShell : ∀ R ≥ 1, (∫⁻ r in Icc (R/2) (2*R), ‖spatialMeasureFourier α r‖ₑ^2) ≤
      C * ENNReal.ofReal (R^(-γ))) :
    ∃ β : Measure ℝ, β = (α univ)⁻¹ • α ∧ IsProbabilityMeasure β ∧
      β Jᶜ = 0 ∧ β ≪ volume ∧ IsCompact J ∧
      ∀ R ≥ 1, (∫⁻ r in Icc (R/2) (2*R), ‖spatialMeasureFourier β r‖ₑ^2) ≤
        ((α univ)⁻¹^2 * C) * ENNReal.ofReal (R^(-γ)) := by
  let c := (α univ)⁻¹
  let β := c • α
  have hc : c ≠ ⊤ := by simpa [c] using hpos.ne'
  refine ⟨β,rfl,⟨?_⟩,?_,?_,hJ,?_⟩
  · rw [show β = c • α from rfl,Measure.smul_apply]
    exact ENNReal.inv_mul_cancel hpos.ne' (measure_ne_top α _)
  · rw [show β = c • α from rfl,Measure.smul_apply,hsupp,smul_zero]
  · exact Measure.AbsolutelyContinuous.mk (fun t _ hn => by
      rw [show β = c • α from rfl,Measure.smul_apply,hac hn,smul_zero])
  · intro R hR
    rw [show β = c • α from rfl,smoothPatch_fourier_shell_smul α c hc, mul_assoc]
    exact mul_le_mul_left' (hShell R hR) _

/-- The exact pushforward of two compact restricted source laws is
supported on the distance set of the original compact set. -/
theorem smoothPatch_compact_restriction_distance_law
    {M : Type*} [MetricSpace M] [MeasurableSpace M] [BorelSpace M]
    [SecondCountableTopology M]
    (μ ν : Measure M) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (E C D : Set M) (hE : IsCompact E) (hC : IsCompact C) (hD : IsCompact D)
    (hμ : 0 < (μ.restrict E) C) (hν : 0 < (ν.restrict E) D) :
    let α := (((μ.restrict E).restrict C).prod ((ν.restrict E).restrict D)).map
      (fun p : M × M => dist p.1 p.2)
    0 < α univ ∧ α (metricDistanceSet E)ᶜ = 0 := by
  dsimp
  rw [Measure.map_apply measurable_dist MeasurableSet.univ,preimage_univ,
    ← univ_prod_univ,Measure.prod_prod,Measure.restrict_apply MeasurableSet.univ,
    Measure.restrict_apply MeasurableSet.univ,univ_inter,univ_inter]
  refine ⟨ENNReal.mul_pos_iff.mpr ⟨hμ,hν⟩,?_⟩
  have hm : MeasurableSet (metricDistanceSet E)ᶜ :=
    (isCompact_metricDistanceSet hE).measurableSet.compl
  rw [Measure.restrict_restrict hC.measurableSet, Measure.restrict_restrict hD.measurableSet,
    Measure.prod_restrict,Measure.map_apply measurable_dist hm,
    Measure.restrict_apply (measurable_dist hm)]
  have hEmpty : (fun p : M × M => dist p.1 p.2) ⁻¹' (metricDistanceSet E)ᶜ ∩
      ((C ∩ E) ×ˢ (D ∩ E)) = ∅ := by
    apply Set.eq_empty_iff_forall_not_mem.mpr
    rintro p ⟨hbad,hp⟩
    exact hbad ⟨p,⟨hp.1.2,hp.2.2⟩,rfl⟩
  rw [hEmpty,measure_empty]

/-- A rank/transverse locus of positive mass and genuine local shell
certificates yields one positive compact rectangular distance law and
a normalized probability on the original distance set. It never assigns
the Fourier estimate of a rectangle to its intersection with the locus. -/
theorem smoothPatch_positive_local_distance_probability
    {M : Type*} [MetricSpace M] [MeasurableSpace M] [BorelSpace M]
    [SecondCountableTopology M] [ProperSpace M]
    (μ ν : Measure M) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (E : Set M) (hE : IsCompact E) (S : Set (M × M))
    (hS : 0 < ((μ.restrict E).prod (ν.restrict E)) S)
    (hLocal : ∀ p ∈ S, ∃ r > 0,
      let α := (((μ.restrict E).restrict (closedBall p.1 r)).prod
        ((ν.restrict E).restrict (closedBall p.2 r))).map
        (fun p : M × M => dist p.1 p.2)
      α ≪ volume ∧ ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∃ γ > (0:ℝ),
        ∀ R ≥ 1, (∫⁻ r in Icc (R/2) (2*R), ‖spatialMeasureFourier α r‖ₑ^2) ≤
          C * ENNReal.ofReal (R^(-γ))) :
    ∃ x y : M, ∃ r > 0, ∃ α β : Measure ℝ,
      α = (((μ.restrict E).restrict (closedBall x r)).prod
        ((ν.restrict E).restrict (closedBall y r))).map
        (fun p : M × M => dist p.1 p.2) ∧
      0 < α univ ∧ β = (α univ)⁻¹ • α ∧ IsProbabilityMeasure β ∧
      β (metricDistanceSet E)ᶜ = 0 ∧ β ≪ volume ∧
      ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∃ γ > (0:ℝ),
        ∀ R ≥ 1, (∫⁻ r in Icc (R/2) (2*R), ‖spatialMeasureFourier β r‖ₑ^2) ≤
          C * ENNReal.ofReal (R^(-γ)) := by
  let P (A B : Set M) :=
    let α := (((μ.restrict E).restrict A).prod ((ν.restrict E).restrict B)).map
      (fun p : M × M => dist p.1 p.2)
    α ≪ volume ∧ ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∃ γ > (0:ℝ),
      ∀ R ≥ 1, (∫⁻ r in Icc (R/2) (2*R), ‖spatialMeasureFourier α r‖ₑ^2) ≤
        C * ENNReal.ofReal (R^(-γ))
  obtain ⟨p,r,hr,hP,hcompact₁,hcompact₂,_,hpos₁,hpos₂⟩ :=
    smoothPatch_positive_compact_rectangle (μ.restrict E) (ν.restrict E) S hS P hLocal
  let α := (((μ.restrict E).restrict (closedBall p.1 r)).prod
    ((ν.restrict E).restrict (closedBall p.2 r))).map
    (fun p : M × M => dist p.1 p.2)
  have hα : 0 < α univ ∧ α (metricDistanceSet E)ᶜ = 0 :=
    smoothPatch_compact_restriction_distance_law μ ν E _ _ hE hcompact₁ hcompact₂ hpos₁ hpos₂
  haveI : IsFiniteMeasure α := Measure.isFiniteMeasure_map _ _
  obtain ⟨hac,C,hC,γ,hγ,hShell⟩ := hP
  obtain ⟨β,hβ,hprob,hsupp,hacβ,_,hshβ⟩ :=
    smoothPatch_normalize_compact_law α (metricDistanceSet E) (isCompact_metricDistanceSet hE)
      hα.1 hα.2 hac C γ hShell
  refine ⟨p.1,p.2,r,hr,α,β,rfl,hα.1,hβ,hprob,hsupp,hacβ,
    (α univ)⁻¹^2*C,?_ ,γ,hγ,hshβ⟩
  apply ENNReal.mul_ne_top _ hC
  exact ENNReal.pow_ne_top (by simpa using hα.1.ne')

/-- Branch selection for an actual smooth chart: on the transverse
locus use its local certificate; on the tangential locus, the
unequal-tangent subrelation is removed by the proven original-product
nullity theorem. On the equal-tangent locus use its local rank
certificate. All remaining local laws are unnormalized. -/
theorem smoothPatch_actual_rank_transverse_selection
    {d m : ℕ} {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {μ ν : Measure (Fin d → ℝ)} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {s : ℝ≥0} (h : FrostmanBound μ s) (hm : (m : ℝ≥0) < s)
    (Exp Log : (Fin d → ℝ) → (Fin d → ℝ) → (Fin d → ℝ))
    (Q : (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] W)
    (H : (Fin d → ℝ) → Submodule ℝ (Fin d → ℝ))
    (hQ : ∀ y, LinearMap.ker (Q y).toLinearMap = H y)
    (ψ : (Fin (m+1) → ℝ) → (Fin d → ℝ))
    (χ : (Fin d → ℝ) → (Fin (m+1) → ℝ))
    (U : Set ((Fin d → ℝ) × (Fin d → ℝ))) (hU : IsOpen U)
    (hψχ : ∀ p ∈ U, ψ (χ p.2) = p.2)
    (hLog : ∀ p ∈ U, ContDiffAt ℝ 1 (Log p.1) p.2)
    (hψ : ∀ p ∈ U, ContDiffAt ℝ 1 ψ (χ p.2))
    (hg : ContinuousOn (fun p => Q p.1 (Log p.1 p.2)) U)
    (hD : ContinuousOn (fun p => (Q p.1).comp
      ((fderiv ℝ (Log p.1) p.2).comp (fderiv ℝ ψ (χ p.2)))) U)
    (A : Set ((Fin d → ℝ) × (Fin d → ℝ))) (hAU : A ⊆ U)
    (hInv : ∀ p ∈ A, Log p.1 p.2 ∈ H p.1 →
      DifferentiableAt ℝ (Exp p.1) (Log p.1 p.2) ∧
      Exp p.1 (Log p.1 p.2) = p.2 ∧
      (∀ᶠ z in 𝓝 p.2, Exp p.1 (Log p.1 z) = z) ∧
      (∀ᶠ w in 𝓝 (Log p.1 p.2), Log p.1 (Exp p.1 w) = w) ∧
      Module.finrank ℝ (LinearMap.range (fderiv ℝ ψ (χ p.2)).toLinearMap) =
      Module.finrank ℝ ((H p.1).map (fderiv ℝ (Exp p.1) (Log p.1 p.2)).toLinearMap))
    (F : ((Fin d → ℝ) × (Fin d → ℝ)) → ℝ) (hF : Measurable F)
    (hTrans : ∀ p ∈ A, Log p.1 p.2 ∉ H p.1 → ∃ r > 0,
      ((ν.restrict (closedBall p.1 r)).prod (μ.restrict (closedBall p.2 r))).map F ≪ volume)
    (hRank : ∀ p ∈ A, Log p.1 p.2 ∈ H p.1 →
      LinearMap.range (fderiv ℝ ψ (χ p.2)).toLinearMap =
        (H p.1).map (fderiv ℝ (Exp p.1) (Log p.1 p.2)).toLinearMap →
      ∃ r > 0, ((ν.restrict (closedBall p.1 r)).prod
        (μ.restrict (closedBall p.2 r))).map F ≪ volume) :
    ((ν.prod μ).restrict A).map F ≪ volume := by
  let T := {p ∈ A | Log p.1 p.2 ∉ H p.1}
  let R := {p ∈ A | Log p.1 p.2 ∈ H p.1 ∧
      LinearMap.range (fderiv ℝ ψ (χ p.2)).toLinearMap =
        (H p.1).map (fderiv ℝ (Exp p.1) (Log p.1 p.2)).toLinearMap}
  let B := {p ∈ A | Log p.1 p.2 ∈ H p.1 ∧
      LinearMap.range (fderiv ℝ ψ (χ p.2)).toLinearMap ≠
        (H p.1).map (fderiv ℝ (Exp p.1) (Log p.1 p.2)).toLinearMap}
  have hb : (ν.prod μ) B = 0 := by
    apply h.null_joint_unequal_actual_exp_plate hm Exp Log Q H hQ ψ χ U hU hψχ hLog hψ hg hD
      B (fun _ hp => hAU hp.1)
    rintro p ⟨hp,hL,hNe⟩
    obtain ⟨hExp,hE,hright,hleft,hdim⟩ := hInv p hp hL
    exact ⟨hL,hExp,hE,hright,hleft,hdim,hNe⟩
  apply smoothPatch_rank_transverse_glue ν μ F hF volume A T R B _ hb
    (fun p hp => hTrans p hp.1 hp.2) (fun p hp => hRank p hp.1 hp.2.1 hp.2.2)
  intro p hp
  by_cases hL : Log p.1 p.2 ∈ H p.1
  · by_cases hEq : LinearMap.range (fderiv ℝ ψ (χ p.2)).toLinearMap =
      (H p.1).map (fderiv ℝ (Exp p.1) (Log p.1 p.2)).toLinearMap
    · exact Or.inl (Or.inr ⟨hp,hL,hEq⟩)
    · exact Or.inr ⟨hp,hL,hEq⟩
  · exact Or.inl (Or.inl ⟨hp,hL⟩)

end Falconer
