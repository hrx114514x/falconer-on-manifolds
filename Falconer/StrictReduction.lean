import Falconer.Frostman
import Falconer.Localization
import Falconer.MeasureEndpoint

/-!
# Strict compact Falconer: reduction to separated compact patches

This joins the proved geometric and measure-theoretic interfaces. The two
substantive inputs, existence of positive Frostman measures and absolute
continuity for the intrinsic distance on separated patches, remain explicit
hypotheses. No local-to-global step here substitutes coordinate distance.
-/

open Set MeasureTheory
open scoped ENNReal

namespace Falconer

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [SecondCountableTopology X]

/-- A quantitative notion of separation, sufficient for the analytic transfer. -/
def UniformlySeparated (S T : Set X) : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ S, ∀ y ∈ T, δ ≤ dist x y

/-- Positive Frostman mass plus absolute continuity on all separated compact
subpatches implies positive volume of the compact source's distance set. -/
theorem distanceImage_volume_pos_of_separated_patches {E : Set X}
    (hE : IsCompact E) {μ : Measure X} [IsFiniteMeasure μ] {s : ℝ}
    (hs : 0 < s) (hF : FrostmanBound μ s) (hμ : 0 < μ E)
    (hAC : ∀ S T : Set X, IsCompact S → IsCompact T → S ⊆ E → T ⊆ E →
      UniformlySeparated S T →
      ((μ.restrict S).prod (μ.restrict T)).map (fun p : X × X => dist p.1 p.2) ≪
        volume) :
    0 < volume (distanceImage E E) := by
  letI : NoAtoms μ := hF.noAtoms hs
  obtain ⟨C, hC, hCD, hcover⟩ := countable_offDiagonal_rectangles E E
  letI := hC.toEncodable
  let P := E ×ˢ E
  let S (p : C) := E ∩ Metric.closedBall p.val.1 (dist p.val.1 p.val.2 / 4)
  let T (p : C) := E ∩ Metric.closedBall p.val.2 (dist p.val.1 p.val.2 / 4)
  let R (p : C) := S p ×ˢ T p
  let μE := (μ.prod μ).restrict P
  have hRmeas (p : C) : MeasurableSet (R p) :=
    ((hE.inter_right Metric.isClosed_closedBall).measurableSet).prod
      ((hE.inter_right Metric.isClosed_closedBall).measurableSet)
  have hRsub (p : C) : R p ⊆ P := fun _ hp => ⟨hp.1.1, hp.2.1⟩
  have hgood : μE ((⋃ p, R p)ᶜ) = 0 := by
    rw [Measure.restrict_apply (MeasurableSet.iUnion hRmeas).compl]
    refine measure_mono_null ?_ (prod_diagonal_null_of_noAtoms μ μ)
    intro p hp
    by_contra hpdiag
    have hpne : p.1 ≠ p.2 := by
      intro heq
      exact hpdiag heq
    have hpCover := hcover.le (show p ∈ {p ∈ E ×ˢ E | p.1 ≠ p.2} from ⟨hp.2, hpne⟩)
    obtain ⟨q, hq⟩ := mem_iUnion.mp hpCover
    obtain ⟨hqC, hqR⟩ := mem_iUnion.mp hq
    exact hp.1 (mem_iUnion.mpr ⟨⟨q, hqC⟩, hqR⟩)
  have hlocal (p : C) :
      (μE.restrict (R p)).map (fun q : X × X => dist q.1 q.2) ≪ volume := by
    have hsep : UniformlySeparated (S p) (T p) := by
      refine ⟨dist p.val.1 p.val.2 / 2, half_pos (dist_pos.mpr (hCD p.property).2), ?_⟩
      intro x hx y hy
      exact half_dist_le_dist_of_mem_closedBalls hx.2 hy.2
    change (((μ.prod μ).restrict P).restrict (R p)).map _ ≪ volume
    rw [Measure.restrict_restrict (hRmeas p), inter_eq_left.mpr (hRsub p)]
    change ((μ.prod μ).restrict (S p ×ˢ T p)).map _ ≪ volume
    rw [← Measure.prod_restrict]
    exact hAC _ _ (hE.inter_right Metric.isClosed_closedBall)
      (hE.inter_right Metric.isClosed_closedBall) inter_subset_left inter_subset_left hsep
  have hproduct : 0 < (μ.prod μ) P := by
    change 0 < (μ.prod μ) (E ×ˢ E)
    rw [Measure.prod_prod]
    exact ENNReal.mul_pos_iff.mpr ⟨hμ, hμ⟩
  exact volume_metricDistanceSet_pos_of_relation (μ := μ) (ν := μ)
    (R := P) Subset.rfl hproduct
    (map_absolutelyContinuous_of_countable_cover measurable_dist R hgood hlocal)

/-- Strict compact-set conclusion from a Frostman existence input and the
separated-patch estimate on sufficiently small closed coordinate balls. -/
theorem strict_compact_falconer_of_local_inputs
    (d : ℕ) (hd : 2 ≤ d) {E : Set X} (hE : IsCompact E)
    (hDim : (d : ℝ≥0∞) / 2 < dimH E)
    (hF : ∀ K : Set X, IsCompact K → (d : ℝ≥0∞) / 2 < dimH K →
      ∃ (s : ℝ) (μ : Measure X), (d : ℝ) / 2 < s ∧
        IsFiniteMeasure μ ∧ FrostmanBound μ s ∧ 0 < μ K)
    (hAC : ∀ x : X, ∃ ρ : ℝ, 0 < ρ ∧
      ∀ (s : ℝ) (μ : Measure X), (d : ℝ) / 2 < s → IsFiniteMeasure μ →
        FrostmanBound μ s →
        ∀ S T : Set X, IsCompact S → IsCompact T →
          S ⊆ Metric.closedBall x ρ → T ⊆ Metric.closedBall x ρ →
          UniformlySeparated S T →
          ((μ.restrict S).prod (μ.restrict T)).map (fun p : X × X => dist p.1 p.2) ≪
            volume) :
    0 < volume (distanceImage E E) := by
  refine distanceImage_volume_pos_of_local hE hDim ?_
  intro x
  obtain ⟨ρ, hρ, hlocal⟩ := hAC x
  refine ⟨ρ, hρ, ?_⟩
  intro K hK hKsub hKdim
  obtain ⟨s, μ, hs, hfinite, hfrost, hmass⟩ := hF K hK hKdim
  letI : IsFiniteMeasure μ := hfinite
  have hdR : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hs' : 0 < s := by linarith
  apply distanceImage_volume_pos_of_separated_patches hK hs' hfrost hmass
  intro S T hS hT hSK hTK hsep
  exact hlocal s μ hs hfinite hfrost S T hS hT (hSK.trans hKsub) (hTK.trans hKsub) hsep

end Falconer
