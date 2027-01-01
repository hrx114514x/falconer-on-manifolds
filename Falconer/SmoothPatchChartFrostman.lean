import Falconer.Frostman
import Falconer.SmoothPatchCountableCover
import Falconer.SmoothPatchSignedSmoothing
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.Homeomorph.Lemmas

/-! Frostman bounds for exact transported original chart restrictions.
No Jacobian, selection of centers independent of the ball, or
normalization of the source law is used. -/

open Set Metric MeasureTheory
open scoped ENNReal ContDiff NNReal
namespace Falconer

variable {X U : Type*} [MetricSpace X] [MetricSpace U]
    [MeasurableSpace X] [BorelSpace X] [MeasurableSpace U] [BorelSpace U]

/-- The exact chart law obtained by restricting the original source
then pushing by its coordinate inverse has the original mass. -/
theorem smoothPatch_chart_original_mass (μ : Measure X)
    (A : Set X) (χ : X → U) (hχ : Measurable χ) :
    ((μ.restrict A).map χ) univ = μ A := by
  rw [Measure.map_apply hχ MeasurableSet.univ,preimage_univ,
    Measure.restrict_apply MeasurableSet.univ,univ_inter]

/-- The original chart-restricted pushforward is carried by the chosen
coordinate support. This conclusion is independent of any Frostman bound. -/
theorem smoothPatch_chart_support (μ : Measure X)
    (A : Set X) (K : Set U) (hK : MeasurableSet K)
    (χ : X → U) (hχ : Measurable χ) (hmap : MapsTo χ A K) :
    ((μ.restrict A).map χ) Kᶜ = 0 := by
  rw [Measure.map_apply hχ hK.compl,Measure.restrict_apply (hχ hK.compl)]
  have hE : χ ⁻¹' Kᶜ ∩ A = ∅ := by
    apply eq_empty_iff_forall_not_mem.mpr
    rintro x ⟨hx,hA⟩
    exact hx (hmap hA)
  rw [hE,measure_empty]

/-- Inverse chart transport preserves the Frostman exponent. If a
coordinate ball meets the original support, use the corresponding
original point as center and increase the radius by 2L. If not, its
mass is exactly zero. The Lipschitz bound on the forward chart is
only required on the coordinate support. -/
theorem FrostmanBound.chart_restrict_map {μ : Measure X} {s : ℝ}
    (h : FrostmanBound μ s)
    (A : Set X) (K : Set U) (ψ : U → X) (χ : X → U)
    (hχ : Measurable χ) (hmap : MapsTo χ A K) (hInv : ∀ x ∈ A, ψ (χ x) = x)
    (L : ℝ) (hL : 0 < L)
    (hLip : ∀ u ∈ K, ∀ v ∈ K, dist (ψ u) (ψ v) ≤ L * dist u v) :
    FrostmanBound ((μ.restrict A).map χ) s := by
  obtain ⟨C,hC,hF⟩ := h
  refine ⟨C*(2*L)^s,by positivity,?_⟩
  intro u r hr
  rw [Measure.map_apply hχ isClosed_closedBall.measurableSet,
    Measure.restrict_apply (hχ isClosed_closedBall.measurableSet)]
  by_cases hN : (χ ⁻¹' closedBall u r ∩ A).Nonempty
  · obtain ⟨x,hxB,hxA⟩ := hN
    have hsub : χ ⁻¹' closedBall u r ∩ A ⊆ closedBall x ((2*L)*r) := by
      rintro y ⟨hyB,hyA⟩
      have hx : dist (χ x) u ≤ r := mem_closedBall.mp hxB
      have hy : dist (χ y) u ≤ r := mem_closedBall.mp hyB
      have hpair : dist (χ y) (χ x) ≤ 2*r := by
        linarith [dist_triangle (χ y) u (χ x),dist_comm u (χ x)]
      apply mem_closedBall.mpr
      have hl := hLip (χ y) (hmap hyA) (χ x) (hmap hxA)
      rw [hInv y hyA,hInv x hxA] at hl
      exact hl.trans (by nlinarith [mul_le_mul_of_nonneg_left hpair hL.le])
    refine (measure_mono hsub).trans ((hF x ((2*L)*r) (by positivity)).trans_eq ?_)
    rw [Real.mul_rpow (by positivity : 0 ≤ 2*L) hr.le]
    congr 1
    ring
  · rw [Set.not_nonempty_iff_eq_empty.mp hN,measure_empty]
    exact zero_le _

/-- A genuine C¹ chart on a larger open ball has a finite positive
Lipschitz constant on every smaller closed ball, from compact
derivative bounds and the convex mean-value inequality. -/
theorem smoothPatch_smooth_chart_lipschitz
    {V E : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (ψ : V → E) (a : V) (r R : ℝ) (hrR : r < R)
    (hψ : ContDiffOn ℝ 1 ψ (ball a R)) :
    ∃ L > (0:ℝ), ∀ u ∈ closedBall a r, ∀ v ∈ closedBall a r,
      dist (ψ u) (ψ v) ≤ L * dist u v := by
  have hsub := closedBall_subset_ball (x := a) hrR
  obtain ⟨C,hC⟩ := (isCompact_closedBall a r).exists_bound_of_continuousOn
    ((hψ.continuousOn_fderiv_of_isOpen isOpen_ball (by simp)).mono hsub)
  let L := max 1 C
  refine ⟨L,lt_of_lt_of_le zero_lt_one (le_max_left _ _),?_⟩
  intro u hu v hv
  rw [dist_eq_norm,dist_eq_norm]
  exact (convex_closedBall a r).norm_image_sub_le_of_norm_fderiv_le
    (fun p hp => ((hψ.contDiffAt (isOpen_ball.mem_nhds (hsub hp))).differentiableAt (by simp)))
    (fun p hp => (hC p hp).trans (le_max_right _ _)) hv hu

/-- Compact injective charts have measurable inverses on their actual
images, extended arbitrarily away from that compact image. -/
theorem smoothPatch_compact_chart_measurable_inverse [Nonempty U]
    (ψ : U → X) (K : Set U) (hK : IsCompact K)
    (hψ : ContinuousOn ψ K) (hi : InjOn ψ K) :
    ∃ χ : X → U, Measurable χ ∧ MapsTo χ (ψ '' K) K ∧
      ∀ x ∈ ψ '' K, ψ (χ x) = x := by
  classical
  let g : K → ψ '' K := fun u => ⟨ψ u,⟨u,u.property,rfl⟩⟩
  have hg : Continuous g := hψ.restrict.subtype_mk _
  have hgi : Function.Injective g := fun x y hxy =>
    Subtype.ext (hi x.property y.property (congrArg Subtype.val hxy))
  have hgs : Function.Surjective g := by
    rintro ⟨x,u,hu,rfl⟩
    exact ⟨⟨u,hu⟩,rfl⟩
  letI : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let e := Equiv.ofBijective g ⟨hgi,hgs⟩
  let f : K ≃ₜ ψ '' K := Continuous.homeoOfEquivCompactToT2
    (show Continuous e from hg)
  have hImg : IsCompact (ψ '' K) := hK.image_of_continuousOn hψ
  have hM : Measurable (fun x : ψ '' K => (f.symm x : U)) :=
    (continuous_subtype_val.comp f.symm.continuous).measurable
  obtain ⟨χ,hχ,hχf⟩ := (MeasurableEmbedding.subtype_coe hImg.measurableSet).exists_measurable_extend hM
    (fun _ => (inferInstance : Nonempty U))
  refine ⟨χ,hχ,?_,?_⟩
  · intro x hx
    have hh := congrFun hχf (⟨x,hx⟩ : ψ '' K)
    change χ x = (f.symm ⟨x,hx⟩ : U) at hh
    rw [hh]
    exact (f.symm ⟨x,hx⟩).property
  · intro x hx
    have hh := congrFun hχf (⟨x,hx⟩ : ψ '' K)
    change χ x = (f.symm ⟨x,hx⟩ : U) at hh
    rw [hh]
    exact congrArg Subtype.val (f.apply_symm_apply ⟨x,hx⟩)

/-- A continuous chart on a compact coordinate support can be extended
measurably off that support, without asserting arbitrary off-support
regularity. -/
theorem smoothPatch_compact_chart_measurable_forward [Nonempty X]
    (ψ : U → X) (K : Set U) (hK : IsCompact K)
    (hψ : ContinuousOn ψ K) :
    ∃ φ : U → X, Measurable φ ∧ ∀ u ∈ K, φ u = ψ u := by
  have hm : Measurable (fun u : K => ψ u) := hψ.restrict.measurable
  obtain ⟨φ,hφ,heq⟩ := (MeasurableEmbedding.subtype_coe hK.measurableSet).exists_measurable_extend hm
    (fun _ => (inferInstance : Nonempty X))
  exact ⟨φ,hφ,fun u hu => congrFun heq (⟨u,hu⟩ : K)⟩

/-- A smooth compact injective chart gives an actual measurable
coordinate law which has the original mass, compact support, and
the unchanged Frostman exponent. Only the Frostman constant changes. -/
theorem smoothPatch_compact_smooth_chart_frostman
    {V E : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) (s : ℝ) (hF : FrostmanBound μ s)
    (ψ : V → E) (a : V) (r R : ℝ) (hrR : r < R)
    (hψ : ContDiffOn ℝ 1 ψ (ball a R))
    (hi : InjOn ψ (closedBall a r))
    (A : Set E) (hA : A ⊆ ψ '' closedBall a r) :
    ∃ χ : E → V, ∃ φ : V → E, Measurable χ ∧ Measurable φ ∧
      (∀ u ∈ closedBall a r, φ u = ψ u) ∧
      MapsTo χ A (closedBall a r) ∧ (∀ x ∈ A, φ (χ x) = x) ∧
      ((μ.restrict A).map χ) univ = μ A ∧
      ((μ.restrict A).map χ) (closedBall a r)ᶜ = 0 ∧
      FrostmanBound ((μ.restrict A).map χ) s := by
  have hK := isCompact_closedBall a r
  have hcont := hψ.continuousOn.mono (closedBall_subset_ball hrR)
  obtain ⟨χ,hχ,hmap,hInv⟩ := smoothPatch_compact_chart_measurable_inverse ψ _ hK hcont hi
  obtain ⟨φ,hφ,hφψ⟩ := smoothPatch_compact_chart_measurable_forward ψ _ hK hcont
  obtain ⟨L,hL,hLip⟩ := smoothPatch_smooth_chart_lipschitz ψ a r R hrR hψ
  refine ⟨χ,φ,hχ,hφ,hφψ,hmap.mono hA Subset.rfl,
    fun x hx => (hφψ (χ x) (hmap (hA hx))).trans (hInv x (hA hx)),?_,?_,?_⟩
  · exact smoothPatch_chart_original_mass μ A χ hχ
  · exact smoothPatch_chart_support μ A _ isClosed_closedBall.measurableSet χ hχ (hmap.mono hA Subset.rfl)
  · exact hF.chart_restrict_map A _ ψ χ hχ (hmap.mono hA Subset.rfl)
      (fun x hx => hInv x (hA hx)) L hL hLip

/-- On two actual chart restrictions, both coordinate Frostman
bounds and compact supports hold, and the genuine original product
distance law transports exactly. No Jacobian multiplication occurs
for either marginal or their product. -/
theorem smoothPatch_chart_product_frostman
    {Y V Z : Type*} [MetricSpace Y] [MetricSpace V]
    [SecondCountableTopology X] [SecondCountableTopology Y]
    [MeasurableSpace Y] [BorelSpace Y] [MeasurableSpace V] [BorelSpace V]
    [MeasurableSpace Z]
    (μ : Measure X) (ν : Measure Y) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (s : ℝ) (hμ : FrostmanBound μ s) (hν : FrostmanBound ν s)
    (A : Set X) (B : Set Y) (hA : MeasurableSet A) (hB : MeasurableSet B)
    (K : Set U) (T : Set V) (hK : MeasurableSet K) (hT : MeasurableSet T)
    (ψ : U → X) (φ : V → Y) (χ : X → U) (ζ : Y → V)
    (hψ : Measurable ψ) (hφ : Measurable φ) (hχ : Measurable χ) (hζ : Measurable ζ)
    (hmap₁ : MapsTo χ A K) (hmap₂ : MapsTo ζ B T)
    (hInv₁ : ∀ x ∈ A, ψ (χ x) = x) (hInv₂ : ∀ y ∈ B, φ (ζ y) = y)
    (L₁ L₂ : ℝ) (hL₁ : 0 < L₁) (hL₂ : 0 < L₂)
    (hLip₁ : ∀ u ∈ K, ∀ v ∈ K, dist (ψ u) (ψ v) ≤ L₁ * dist u v)
    (hLip₂ : ∀ u ∈ T, ∀ v ∈ T, dist (φ u) (φ v) ≤ L₂ * dist u v)
    (D : X × Y → Z) (hD : Measurable D) :
    let α := (μ.restrict A).map χ
    let β := (ν.restrict B).map ζ
    FrostmanBound α s ∧ FrostmanBound β s ∧ α univ = μ A ∧ β univ = ν B ∧
      (α.prod β) (K ×ˢ T)ᶜ = 0 ∧
      ((μ.prod ν).restrict (A ×ˢ B)).map D =
        (α.prod β).map (fun p : U × V => D (ψ p.1,φ p.2)) := by
  dsimp
  refine ⟨hμ.chart_restrict_map A K ψ χ hχ hmap₁ hInv₁ L₁ hL₁ hLip₁,
    hν.chart_restrict_map B T φ ζ hζ hmap₂ hInv₂ L₂ hL₂ hLip₂,
    smoothPatch_chart_original_mass μ A χ hχ,smoothPatch_chart_original_mass ν B ζ hζ,?_,?_⟩
  · exact Measure.measure_prod_compl_eq_zero
      (smoothPatch_chart_support μ A K hK χ hχ hmap₁)
      (smoothPatch_chart_support ν B T hT ζ hζ hmap₂)
  · exact smoothPatch_original_chart_law μ ν A B hA hB ψ φ χ ζ hψ hφ hχ hζ hInv₁ hInv₂ D hD

end Falconer
