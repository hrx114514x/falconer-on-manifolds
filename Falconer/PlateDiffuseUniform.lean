import Mathlib.MeasureTheory.Measure.MeasureSpace
import Mathlib.MeasureTheory.Measure.Restrict
import Mathlib.MeasureTheory.Measure.Typeclasses.Finite
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Topology.MetricSpace.Pseudo.Constructions
import Mathlib.Tactic

/-! Uniform vanishing of diffuse plate bands on compact parameter and source
spaces. The diffuse exact-zero assumption is indispensable; this does not
address the smooth-patch branch. -/

open Set MeasureTheory
open scoped ENNReal
namespace Falconer

section
variable {P X : Type*} [PseudoMetricSpace P] [PseudoMetricSpace X]
    [MeasurableSpace X] [BorelSpace X]

def plateBand (F : P × X → ℝ) (p : P) (r : ℝ) : Set X :=
  {x | |F (p,x)| ≤ r}

theorem plateBand_mono (F : P × X → ℝ) (p : P) {r s : ℝ} (hrs : r ≤ s) :
    plateBand F p r ⊆ plateBand F p s := fun _ h => le_trans h hrs

theorem plateBand_measurable (F : P × X → ℝ) (hF : Continuous F)
    (p : P) (r : ℝ) : MeasurableSet (plateBand F p r) :=
  measurableSet_le ((hF.comp (continuous_const.prodMk continuous_id)).abs.measurable) measurable_const

theorem plateBand_intersection (F : P × X → ℝ) (p : P) :
    (⋂ n : ℕ, plateBand F p (1 / ((n : ℝ)+1))) = {x | F (p,x) = 0} := by
  ext x
  rw [mem_iInter]
  change (∀ n : ℕ, |F (p,x)| ≤ 1 / ((n : ℝ)+1)) ↔ _
  constructor
  · intro h
    change F (p,x) = 0
    by_contra hz
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (abs_pos.mpr hz)
    exact (not_lt_of_ge (h n)) hn
  · intro hz n
    change F (p,x) = 0 at hz
    rw [hz, abs_zero]
    positivity

/-- Diffuseness implies arbitrary small positive-radius band mass at
each fixed parameter by continuity of the finite measure from above. -/
theorem plateBand_pointwise_small (μ : Measure X) [IsFiniteMeasure μ]
    (F : P × X → ℝ) (hF : Continuous F) (p : P)
    (hzero : μ {x | F (p,x) = 0} = 0)
    {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ r : ℝ, 0 < r ∧ μ (plateBand F p r) < ε := by
  let S := fun n : ℕ => plateBand F p (1 / ((n : ℝ)+1))
  have ha : Antitone S := by
    intro n m hnm
    apply plateBand_mono
    apply one_div_le_one_div_of_le (by positivity)
    exact add_le_add_right (by exact_mod_cast hnm) 1
  have hi := ha.measure_iInter
    (fun n => (plateBand_measurable F hF p _).nullMeasurableSet)
    ⟨0, measure_ne_top μ (S 0)⟩
  change μ (⋂ n : ℕ, plateBand F p (1 / ((n : ℝ)+1))) = ⨅ n, μ (S n) at hi
  rw [plateBand_intersection, hzero] at hi
  by_contra! hc
  have hl : ε ≤ ⨅ n, μ (S n) :=
    le_iInf fun n => hc _ (by positivity)
  rw [← hi] at hl
  exact (not_le_of_gt hε) hl

/-- A uniform modulus in the parameter, valid at every source point, transfers
a narrow band at a nearby parameter to one wider band at the reference. -/
theorem plateBand_subset_of_uniform_error (F : P × X → ℝ) (p q : P)
    {r e : ℝ} (herr : ∀ x, |F (q,x) - F (p,x)| ≤ e) :
    plateBand F q r ⊆ plateBand F p (r+e) := by
  intro x hx
  change |F (q,x)| ≤ r at hx
  change |F (p,x)| ≤ r+e
  calc
    |F (p,x)| = |F (q,x) - (F (q,x) - F (p,x))| := by congr 1 <;> ring
    _ ≤ |F (q,x)| + |F (q,x) - F (p,x)| := abs_sub _ _
    _ ≤ r+e := add_le_add hx (herr x)

/-- The initial diffuse estimate: a single positive radius controls
every parameter. No measurable selector of reference planes is used. -/
theorem plateBand_uniform_small_of_uniformContinuous [CompactSpace P]
    (μ : Measure X) [IsFiniteMeasure μ] (F : P × X → ℝ)
    (hF : Continuous F) (hu : UniformContinuous F)
    (hzero : ∀ p : P, μ {x | F (p,x) = 0} = 0)
    {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ r : ℝ, 0 < r ∧ ∀ p : P, μ (plateBand F p r) < ε := by
  classical
  choose r hr hmass using fun p => plateBand_pointwise_small μ F hF p (hzero p) hε
  choose δ hδ hclose using fun p => Metric.uniformContinuous_iff.mp hu (r p / 2) (div_pos (hr p) (by norm_num))
  have hcover : (univ : Set P) ⊆ ⋃ p : P, Metric.ball p (δ p) := by
    intro p _
    exact mem_iUnion.mpr ⟨p, Metric.mem_ball_self (hδ p)⟩
  obtain ⟨T, hT⟩ := isCompact_univ.elim_finite_subcover
    (fun p => Metric.ball p (δ p)) (fun _ => Metric.isOpen_ball) hcover
  have hrmin : ∃ a : ℝ, 0 < a ∧ ∀ p ∈ T, a ≤ r p / 2 := by
    clear hT
    induction T using Finset.induction with
    | empty => exact ⟨1, by norm_num, by simp⟩
    | @insert p T hp ih =>
      obtain ⟨a, ha, hamin⟩ := ih
      refine ⟨min a (r p / 2), lt_min ha (div_pos (hr p) (by norm_num)), ?_⟩
      intro q hq
      rcases Finset.mem_insert.mp hq with rfl | hq
      · exact min_le_right _ _
      · exact (min_le_left _ _).trans (hamin q hq)
  obtain ⟨a, ha, hamin⟩ := hrmin
  refine ⟨a, ha, ?_⟩
  intro q
  obtain ⟨p, hp⟩ := mem_iUnion.mp (hT (mem_univ q))
  obtain ⟨hpT, hqp⟩ := mem_iUnion.mp hp
  have herr : ∀ x, |F (q,x) - F (p,x)| ≤ r p / 2 := by
    intro x
    have h : dist (q,x) (p,x) < δ p := by
      rw [dist_prod_same_right]
      exact Metric.mem_ball.mp hqp
    exact (by simpa [Real.dist_eq] using (hclose p h).le)
  apply lt_of_le_of_lt (measure_mono ?_) (hmass p)
  exact (plateBand_subset_of_uniform_error F p q herr).trans
    (plateBand_mono F p (by linarith [hamin p hpT]))

/-- Joint continuity on the separated compact parameter/source product
automatically supplies the uniform parameter modulus. -/
theorem plateBand_uniform_small [CompactSpace P] [CompactSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] (F : P × X → ℝ)
    (hF : Continuous F)
    (hzero : ∀ p : P, μ {x | F (p,x) = 0} = 0)
    {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ r : ℝ, 0 < r ∧ ∀ p : P, μ (plateBand F p r) < ε :=
  plateBand_uniform_small_of_uniformContinuous μ F hF
    (CompactSpace.uniformContinuous_of_continuous hF) hzero hε

/-- The decay estimate is uniform also at every sufficiently late positive
geometric scale, including the enlarged initial batch width. -/
theorem plateBand_uniform_geometric [CompactSpace P] [CompactSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] (F : P × X → ℝ)
    (hF : Continuous F) (hzero : ∀ p : P, μ {x | F (p,x) = 0} = 0)
    {ε : ℝ≥0∞} (hε : 0 < ε) {C a : ℝ} (hC : 0 < C)
    (ha : 0 < a) (ha1 : a < 1) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ p : P, μ (plateBand F p (C*a^n)) < ε := by
  obtain ⟨r, hr, hsmall⟩ := plateBand_uniform_small μ F hF hzero hε
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (div_pos hr hC) ha1
  refine ⟨N, fun n hn p => lt_of_le_of_lt (measure_mono (plateBand_mono F p ?_)) (hsmall p)⟩
  have hle : a^n ≤ a^N := pow_le_pow_of_le_one ha.le ha1.le hn
  exact (mul_le_mul_of_nonneg_left hle hC.le).trans
    (by linarith [(lt_div_iff₀ hC).mp hN])

end

section
variable {P X : Type*} [PseudoMetricSpace P] [CompactSpace P]
    [MetricSpace X] [MeasurableSpace X] [BorelSpace X]

/-- Compactness is needed only on the actual source support, not its ambient
coordinate chart. The source is the subtype of the compact support and its
law is the original measure on that subtype. -/
theorem plateBand_uniform_small_on_support (μ : Measure X) [IsFiniteMeasure μ]
    (K : Set X) (hK : IsCompact K) (F : P × X → ℝ)
    (hF : ContinuousOn F (univ ×ˢ K))
    (hzero : ∀ p : P, μ (K ∩ {x | F (p,x) = 0}) = 0)
    {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ r : ℝ, 0 < r ∧ ∀ p : P, μ (K ∩ plateBand F p r) < ε := by
  letI : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let G : P × K → ℝ := fun z => F (z.1, z.2.val)
  have hG : Continuous G := hF.comp_continuous
    (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))
    (fun z => ⟨mem_univ _, z.2.property⟩)
  let ν : Measure K := μ.comap Subtype.val
  have hz : ∀ p : P, ν {x | G (p,x) = 0} = 0 := by
    intro p
    change Measure.comap Subtype.val μ _ = 0
    rw [comap_subtype_coe_apply hK.isClosed.measurableSet]
    have he : Subtype.val '' {x : K | G (p,x) = 0} = K ∩ {x | F (p,x) = 0} := by
      ext x
      simp only [Set.mem_image, Set.mem_inter_iff, Set.mem_setOf_eq]
      constructor
      · rintro ⟨y,hy,rfl⟩
        exact ⟨y.property, hy⟩
      · rintro ⟨hx,hz⟩
        exact ⟨⟨x,hx⟩,hz,rfl⟩
    rw [he, hzero p]
  obtain ⟨r, hr, hsmall⟩ := plateBand_uniform_small ν G hG hz hε
  refine ⟨r, hr, fun p => ?_⟩
  have hs := hsmall p
  change Measure.comap Subtype.val μ _ < ε at hs
  rw [comap_subtype_coe_apply hK.isClosed.measurableSet] at hs
  have he : Subtype.val '' plateBand G p r = K ∩ plateBand F p r := by
    ext x
    simp only [Set.mem_image,Set.mem_inter_iff,plateBand,Set.mem_setOf_eq]
    constructor
    · rintro ⟨y,hy,rfl⟩
      exact ⟨y.property,hy⟩
    · rintro ⟨hx,hz⟩
      exact ⟨⟨x,hx⟩,hz,rfl⟩
  rw [he] at hs
  exact hs

/-- The compact-support form at the actual initial dyadic scale. All late
stages use the same previously obtained diffuse threshold. -/
theorem plateBand_uniform_dyadic_on_support (μ : Measure X) [IsFiniteMeasure μ]
    (K : Set X) (hK : IsCompact K) (F : P × X → ℝ)
    (hF : ContinuousOn F (univ ×ˢ K))
    (hzero : ∀ p : P, μ (K ∩ {x | F (p,x) = 0}) = 0)
    {ε : ℝ≥0∞} (hε : 0 < ε) {C α : ℝ} (hC : 0 < C) (hα : 0 < α) :
    ∃ N : ℕ, ∀ j ≥ N, ∀ p : P,
      μ (K ∩ plateBand F p (C * (2 : ℝ)^(-α * j))) < ε := by
  obtain ⟨r, hr, hsmall⟩ := plateBand_uniform_small_on_support μ K hK F hF hzero hε
  let a : ℝ := (2 : ℝ)^(-α)
  have ha : 0 < a := Real.rpow_pos_of_pos (by norm_num) _
  have ha1 : a < 1 := by
    dsimp [a]
    exact Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (neg_neg_of_pos hα)
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (div_pos hr hC) ha1
  refine ⟨N, fun j hj p => lt_of_le_of_lt (measure_mono (inter_subset_inter_right _ ?_)) (hsmall p)⟩
  apply plateBand_mono
  rw [Real.rpow_mul (by norm_num : 0 ≤ (2 : ℝ)), Real.rpow_natCast]
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one ha.le ha1.le hj) hC.le).trans
    (by linarith [(lt_div_iff₀ hC).mp hN])

/-- A vector-valued plate defining map gives the exact radial-plane band
via its norm. Zero mass of every exact radial plate is the only diffuse
hypothesis here; smoothness of the plate geometry is not inferred. -/
theorem plateBand_vector_uniform_dyadic_on_support {E : Type*}
    [NormedAddCommGroup E]
    (μ : Measure X) [IsFiniteMeasure μ] (K : Set X) (hK : IsCompact K)
    (L : P × X → E) (hL : ContinuousOn L (univ ×ˢ K))
    (hzero : ∀ p : P, μ (K ∩ {x | L (p,x) = 0}) = 0)
    {ε : ℝ≥0∞} (hε : 0 < ε) {C α : ℝ} (hC : 0 < C) (hα : 0 < α) :
    ∃ N : ℕ, ∀ j ≥ N, ∀ p : P,
      μ (K ∩ {x | ‖L (p,x)‖ ≤ C * (2 : ℝ)^(-α * j)}) < ε := by
  let F : P × X → ℝ := fun z => ‖L z‖
  have hF : ContinuousOn F (univ ×ˢ K) := hL.norm
  have hz (p : P) : μ (K ∩ {x | F (p,x) = 0}) = 0 := by
    simpa [F] using hzero p
  obtain ⟨N, hN⟩ := plateBand_uniform_dyadic_on_support μ K hK F hF hz hε hC hα
  exact ⟨N, fun j hj p => by simpa [plateBand, F, abs_of_nonneg (norm_nonneg _)] using hN j hj p⟩

end
end Falconer
