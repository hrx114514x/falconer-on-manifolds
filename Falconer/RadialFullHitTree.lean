import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.MeasureTheory.Integral.Lebesgue.Map
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Tactic

/-! A witness determines inclusion of complete child cells in the local
radial test. Only the hit predicate uses the witness set; the mass of a
hit cell is always its full original class mass. -/
open Set MeasureTheory Metric
open scoped ENNReal BigOperators
namespace Falconer

noncomputable def radialHitChildren {X N : Type*}
    (Q : N → Set X) (children : N → Finset N) (W : Set X) (n : N) : Finset N := by
  classical
  exact (children n).filter fun j => (W ∩ Q j).Nonempty

theorem mem_radialHitChildren {X N : Type*}
    (Q : N → Set X) (children : N → Finset N) (W : Set X) (n j : N) :
    j ∈ radialHitChildren Q children W n ↔ j ∈ children n ∧ (W ∩ Q j).Nonempty := by
  classical
  simp [radialHitChildren]

/-- A witness in an original parent and each hit child can be used
pointwise, with no measurable map selecting those witnesses. -/
theorem radial_full_hit_child_subset {X N E : Type*} [PseudoMetricSpace E]
    (Q : N → Set X) (children : N → Finset N) (W : Set X)
    (f : X → E) (v : E) (δ D : ℝ)
    (hcap : ∀ z ∈ W, dist (f z) v ≤ δ)
    (hsub : ∀ n j, j ∈ children n → Q j ⊆ Q n)
    {n : N}
    (hdiam : ∀ j, j ∈ children n → ∀ z ∈ Q j, ∀ y ∈ Q j, dist (f z) (f y) ≤ D)
    {j : N} {z : X} (hz : z ∈ W ∩ Q n)
    (hj : j ∈ radialHitChildren Q children W n) :
    Q j ⊆ Q n ∩ {y | dist (f z) (f y) ≤ 2*δ+D} := by
  obtain ⟨hchild, u, hu⟩ := (mem_radialHitChildren Q children W n j).mp hj
  intro y hy
  refine ⟨hsub n j hchild hy, ?_⟩
  change dist (f z) (f y) ≤ 2*δ+D
  calc
    _ ≤ dist (f z) v + dist v (f y) := dist_triangle _ _ _
    _ ≤ dist (f z) v + (dist v (f u)+dist (f u) (f y)) :=
      add_le_add_left (dist_triangle _ _ _) _
    _ ≤ 2*δ+D := by
      have h₁ := hcap z hz.1
      have h₂ := hcap u hu.1
      rw [dist_comm (f u) v] at h₂
      linarith [hdiam j hchild u hu.2 y hy]

/-- The sum is of full disjoint child masses, not witness masses. -/
theorem radial_full_hit_mass_le {X N E : Type*} [MeasurableSpace X]
    [PseudoMetricSpace E] (μ : Measure X)
    (Q : N → Set X) (children : N → Finset N) (W : Set X)
    (f : X → E) (v : E) (δ D : ℝ)
    (hcap : ∀ z ∈ W, dist (f z) v ≤ δ)
    (hsub : ∀ n j, j ∈ children n → Q j ⊆ Q n)
    (hdisj : ∀ n, PairwiseDisjoint (↑(children n) : Set N) Q)
    (hmeas : ∀ n, MeasurableSet (Q n))
    (a : ℝ≥0∞) (n : N)
    (hdiam : ∀ j, j ∈ children n → ∀ z ∈ Q j, ∀ y ∈ Q j, dist (f z) (f y) ≤ D)
    (hlocal : ∀ z ∈ W ∩ Q n,
      μ (Q n ∩ {y | dist (f z) (f y) ≤ 2*δ+D}) ≤ a*μ (Q n)) :
    (∑ j ∈ radialHitChildren Q children W n, μ (Q j)) ≤ a*μ (Q n) := by
  classical
  by_cases hn : (W ∩ Q n).Nonempty
  · obtain ⟨z,hz⟩ := hn
    let S := radialHitChildren Q children W n
    have hd : PairwiseDisjoint (↑S : Set N) Q := by
      intro i hi j hj hij
      exact hdisj n ((mem_radialHitChildren Q children W n i).mp hi).1
        ((mem_radialHitChildren Q children W n j).mp hj).1 hij
    rw [← measure_biUnion_finset hd (fun j _ => hmeas j)]
    apply (measure_mono ?_).trans (hlocal z hz)
    intro y hy
    obtain ⟨j,hj,hy⟩ := mem_iUnion₂.mp hy
    exact radial_full_hit_child_subset Q children W f v δ D hcap hsub hdiam hz hj hy
  · have hE : radialHitChildren Q children W n = ∅ := by
      apply Finset.eq_empty_iff_forall_not_mem.mpr
      intro j hj
      obtain ⟨hc,z,hz⟩ := (mem_radialHitChildren Q children W n j).mp hj
      exact hn ⟨z,hz.1,hsub n j hc hz.2⟩
    rw [hE,Finset.sum_empty]
    exact zero_le _

/-- At depth zero charge the full parent. Descending uses only children
with a surviving witness, but does not restrict their original masses. -/
noncomputable def radialHitTreeMass {X N : Type*} [MeasurableSpace X] (μ : Measure X)
    (Q : N → Set X) (children : N → Finset N) (W : Set X) : ℕ → N → ℝ≥0∞
  | 0, n => μ (Q n)
  | k+1, n => ∑ j ∈ radialHitChildren Q children W n, radialHitTreeMass μ Q children W k j

theorem radialHitTreeMass_product {X N : Type*} [MeasurableSpace X]
    (μ : Measure X) (Q : N → Set X) (children : N → Finset N)
    (W : Set X) (a : ℕ → ℝ≥0∞)
    (hstep : ∀ k n, (∑ j ∈ radialHitChildren Q children W n, μ (Q j)) ≤ a k * μ (Q n))
    (k : ℕ) (n : N) :
    radialHitTreeMass μ Q children W k n ≤ (∏ i ∈ Finset.range k, a i)*μ (Q n) := by
  induction k generalizing n with
  | zero => simp [radialHitTreeMass]
  | succ k ih =>
    rw [radialHitTreeMass, Finset.prod_range_succ]
    calc
      _ ≤ ∑ j ∈ radialHitChildren Q children W n,
          (∏ i ∈ Finset.range k, a i)*μ (Q j) :=
        Finset.sum_le_sum (fun j _ => ih j)
      _ = (∏ i ∈ Finset.range k, a i) * (∑ j ∈ radialHitChildren Q children W n, μ (Q j)) := by
        rw [Finset.mul_sum]
      _ ≤ (∏ i ∈ Finset.range k, a i) * (a k * μ (Q n)) :=
        mul_le_mul_left' (hstep k n) _
      _ = _ := by rw [mul_assoc]

/-- Depth-dependent local factors: a child of a parent with remaining
depth k+1 has remaining depth k. Each scale's bound is only imposed at
its corresponding level, not on unrelated nodes. -/
theorem radialHitTreeMass_depth_product {X N : Type*} [MeasurableSpace X]
    (μ : Measure X) (Q : N → Set X) (children : N → Finset N)
    (W : Set X) (a : ℕ → ℝ≥0∞) (depth : N → ℕ)
    (hchild : ∀ k n, depth n = k+1 → ∀ j ∈ children n, depth j = k)
    (hstep : ∀ k n, depth n = k+1 →
      (∑ j ∈ radialHitChildren Q children W n, μ (Q j)) ≤ a k * μ (Q n))
    (k : ℕ) (n : N) (hn : depth n = k) :
    radialHitTreeMass μ Q children W k n ≤ (∏ i ∈ Finset.range k, a i)*μ (Q n) := by
  induction k generalizing n with
  | zero => simp [radialHitTreeMass]
  | succ k ih =>
    rw [radialHitTreeMass, Finset.prod_range_succ]
    calc
      _ ≤ ∑ j ∈ radialHitChildren Q children W n,
          (∏ i ∈ Finset.range k, a i)*μ (Q j) := by
        apply Finset.sum_le_sum
        intro j hj
        exact ih j (hchild k n hn j ((mem_radialHitChildren Q children W n j).mp hj).1)
      _ = (∏ i ∈ Finset.range k, a i) * (∑ j ∈ radialHitChildren Q children W n, μ (Q j)) := by
        rw [Finset.mul_sum]
      _ ≤ (∏ i ∈ Finset.range k, a i) * (a k * μ (Q n)) :=
        mul_le_mul_left' (hstep k n hn) _
      _ = _ := by rw [mul_assoc]

/-- Every actual witness is covered by a hit child. This justifies the
full-mass tree bound for the witness set itself. -/
theorem radialHitTreeMass_witness_le {X N : Type*} [MeasurableSpace X]
    (μ : Measure X) (Q : N → Set X) (children : N → Finset N) (W : Set X)
    (hcover : ∀ n, Q n ⊆ ⋃ j ∈ children n, Q j)
    (k : ℕ) (n : N) :
    μ (W ∩ Q n) ≤ radialHitTreeMass μ Q children W k n := by
  induction k generalizing n with
  | zero => exact measure_mono inter_subset_right
  | succ k ih =>
    rw [radialHitTreeMass]
    have hcov : W ∩ Q n ⊆ ⋃ j ∈ radialHitChildren Q children W n, W ∩ Q j := by
      intro z hz
      obtain ⟨j,hj,hzj⟩ := mem_iUnion₂.mp (hcover n hz.2)
      exact mem_iUnion₂.mpr ⟨j,(mem_radialHitChildren Q children W n j).mpr ⟨hj,z,hz.1,hzj⟩,hz.1,hzj⟩
    exact (measure_mono hcov).trans
      ((measure_biUnion_finset_le _ _).trans (Finset.sum_le_sum (fun j _ => ih j)))

/-- Coverage is needed only at positive remaining depth. Terminal
nodes may have no children, including an isolated retained leaf. -/
theorem radialHitTreeMass_depth_witness_le {X N : Type*} [MeasurableSpace X]
    (μ : Measure X) (Q : N → Set X) (children : N → Finset N) (W : Set X)
    (depth : N → ℕ)
    (hchild : ∀ k n, depth n = k+1 → ∀ j ∈ children n, depth j = k)
    (hcover : ∀ k n, depth n = k+1 → Q n ⊆ ⋃ j ∈ children n, Q j)
    (k : ℕ) (n : N) (hn : depth n = k) :
    μ (W ∩ Q n) ≤ radialHitTreeMass μ Q children W k n := by
  induction k generalizing n with
  | zero => exact measure_mono inter_subset_right
  | succ k ih =>
    rw [radialHitTreeMass]
    have hcov : W ∩ Q n ⊆ ⋃ j ∈ radialHitChildren Q children W n, W ∩ Q j := by
      intro z hz
      obtain ⟨j,hj,hzj⟩ := mem_iUnion₂.mp (hcover k n hn hz.2)
      exact mem_iUnion₂.mpr ⟨j,(mem_radialHitChildren Q children W n j).mpr ⟨hj,z,hz.1,hzj⟩,hz.1,hzj⟩
    exact (measure_mono hcov).trans
      ((measure_biUnion_finset_le _ _).trans (Finset.sum_le_sum (fun j hj =>
        ih j (hchild k n hn j ((mem_radialHitChildren Q children W n j).mp hj).1))))

/-- The probability law on an original parent uses its own full mass.
If that mass is zero the desired unnormalized bound is automatic. -/
theorem radial_normalized_parent_le {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] (Q A : Set X) (a : ℝ≥0∞)
    (h : μ (Q ∩ A) / μ Q ≤ a) :
    μ (Q ∩ A) ≤ a * μ Q := by
  by_cases hQ : μ Q = 0
  · have hz : μ (Q ∩ A) = 0 := le_antisymm ((measure_mono inter_subset_left).trans_eq hQ) (zero_le _)
    simp [hQ,hz]
  · exact (ENNReal.div_le_iff_le_mul (Or.inl hQ) (Or.inl (measure_ne_top μ Q))).mp h

/-- Assemble the actual cap witness bound across the selected tree
levels. Each local bound uses the original parent denominator and
all complete hit children, even if a hit child contains mass not itself
in the surviving witness set. -/
theorem radial_full_hit_cap_product {X N E : Type*} [MeasurableSpace X]
    [PseudoMetricSpace E] (μ : Measure X) [IsFiniteMeasure μ]
    (Q : N → Set X) (children : N → Finset N) (W : Set X)
    (f : X → E) (v : E) (δ : ℝ) (D : ℕ → ℝ)
    (a : ℕ → ℝ≥0∞) (depth : N → ℕ)
    (hcap : ∀ z ∈ W, dist (f z) v ≤ δ)
    (hchild : ∀ k n, depth n = k+1 → ∀ j ∈ children n, depth j = k)
    (hsub : ∀ n j, j ∈ children n → Q j ⊆ Q n)
    (hcover : ∀ k n, depth n = k+1 → Q n ⊆ ⋃ j ∈ children n, Q j)
    (hdiam : ∀ k n, depth n = k+1 → ∀ j ∈ children n,
      ∀ z ∈ Q j, ∀ y ∈ Q j, dist (f z) (f y) ≤ D k)
    (hdisj : ∀ n, PairwiseDisjoint (↑(children n) : Set N) Q)
    (hmeas : ∀ n, MeasurableSet (Q n))
    (hlocal : ∀ k n, depth n = k+1 → ∀ z ∈ W ∩ Q n,
      μ (Q n ∩ {y | dist (f z) (f y) ≤ 2*δ+D k}) / μ (Q n) ≤ a k)
    (k : ℕ) (n : N) (hn : depth n = k) :
    μ (W ∩ Q n) ≤ (∏ i ∈ Finset.range k, a i)*μ (Q n) := by
  apply (radialHitTreeMass_depth_witness_le μ Q children W depth hchild hcover k n hn).trans
  apply radialHitTreeMass_depth_product μ Q children W a depth hchild _ k n hn
  intro l m hm
  apply radial_full_hit_mass_le μ Q children W f v δ (D l) hcap hsub hdisj hmeas (a l) m
    (hdiam l m hm)
  intro z hz
  exact radial_normalized_parent_le μ _ _ _ (hlocal l m hm z hz)

/-- A local-level score is a measurable section mass against the same
original spatial measure. The subset deletion itself is measurable, no
selector of a successful pointwise witness enters that definition. -/
theorem radial_local_score_measurable {X Y : Type*} [MeasurableSpace X]
    [MeasurableSpace Y] (μ : Measure Y) [SFinite μ]
    {A : Set (X × Y)} (hA : MeasurableSet A) :
    Measurable (fun x : X => μ (Prod.mk x ⁻¹' A)) :=
  measurable_measure_prodMk_left hA

theorem radial_local_deletion_measurable {X Y : Type*} [MeasurableSpace X]
    [MeasurableSpace Y] (μ : Measure Y) [SFinite μ]
    {A : Set (X × Y)} (hA : MeasurableSet A) (t : ℝ≥0∞) :
    MeasurableSet {x : X | t < μ (Prod.mk x ⁻¹' A)} :=
  measurableSet_lt measurable_const (radial_local_score_measurable μ hA)

theorem radial_local_deletion_markov {X Y : Type*} [MeasurableSpace X]
    [MeasurableSpace Y] (ν : Measure X) (μ : Measure Y) [SFinite μ]
    {A : Set (X × Y)} (hA : MeasurableSet A) (t : ℝ≥0∞) :
    t * ν {x : X | t < μ (Prod.mk x ⁻¹' A)} ≤
      ∫⁻ x, μ (Prod.mk x ⁻¹' A) ∂ν := by
  apply le_trans (mul_le_mul_left' (measure_mono (show
    {x : X | t < μ (Prod.mk x ⁻¹' A)} ⊆ {x : X | t ≤ μ (Prod.mk x ⁻¹' A)}
    from fun x hx => le_of_lt (show t < μ (Prod.mk x ⁻¹' A) from hx))) t)
  exact mul_meas_ge_le_lintegral (radial_local_score_measurable μ hA) t


/-- Concrete normalized radial score for a fixed original anchor.
The deletion is the score's superlevel set, not a selected witness. -/
theorem radial_actual_local_score_measurable {P X E : Type*} [MeasurableSpace P]
    [MeasurableSpace X] [MeasurableSpace E] [PseudoMetricSpace E] [BorelSpace E]
    [SecondCountableTopology E] (μ : Measure X) [SFinite μ]
    (Q : Set X) (hQ : MeasurableSet Q) (f : P × X → E) (hf : Measurable f)
    (r : ℝ) :
    Measurable (fun p : P × X => μ (Q ∩ {y | dist (f p) (f (p.1,y)) ≤ r}) / μ Q) := by
  let A : Set ((P × X) × X) := {q | q.2 ∈ Q ∧ dist (f q.1) (f (q.1.1,q.2)) ≤ r}
  have hdist : Measurable (fun q : (P × X) × X => dist (f q.1) (f (q.1.1,q.2))) :=
    (hf.comp measurable_fst).dist (hf.comp (measurable_fst.fst.prodMk measurable_snd))
  have hA : MeasurableSet A := (measurable_snd hQ).inter (measurableSet_le hdist measurable_const)
  exact (radial_local_score_measurable μ hA).div_const _

theorem radial_actual_local_deletion_measurable {P X E : Type*} [MeasurableSpace P]
    [MeasurableSpace X] [MeasurableSpace E] [PseudoMetricSpace E] [BorelSpace E]
    [SecondCountableTopology E] (μ : Measure X) [SFinite μ]
    (Q : Set X) (hQ : MeasurableSet Q) (f : P × X → E) (hf : Measurable f)
    (r : ℝ) (a : ℝ≥0∞) :
    MeasurableSet {p : P × X | a < μ (Q ∩ {y | dist (f p) (f (p.1,y)) ≤ r}) / μ Q} :=
  measurableSet_lt measurable_const (radial_actual_local_score_measurable μ Q hQ f hf r)

end Falconer
