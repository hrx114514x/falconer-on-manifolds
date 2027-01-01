import Falconer.ActualRetainedGrid
import Falconer.ActiveIncidence
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov

/-! The finite parallel direction test counts genuinely occupied centers.
Its mean is the sum of the mean pair incidences, including the self pair.
Positive cell-cap incidence then supplies a witness at the cell's anchor. -/
open MeasureTheory Set Metric
open scoped ENNReal BigOperators InnerProductSpace
namespace Falconer

theorem occupied_count_mul_mass {L X : Type*} [MeasurableSpace X]
    (s : Finset L) (Q : L → Set X) (U : Set X) (μ : Measure X) (m : ℝ≥0∞)
    (hQ : ∀ l ∈ s, MeasurableSet (Q l))
    (hdisj : PairwiseDisjoint (↑s : Set L) Q)
    (hlow : ∀ l ∈ s, m ≤ μ (Q l))
    (hsub : ∀ l ∈ s, Q l ⊆ U) :
    (s.card : ℝ≥0∞) * m ≤ μ U := by
  calc
    _ = ∑ _l ∈ s, m := by simp [nsmul_eq_mul]
    _ ≤ ∑ l ∈ s, μ (Q l) := Finset.sum_le_sum hlow
    _ = μ (⋃ l ∈ s, Q l) := (measure_biUnion_finset hdisj hQ).symm
    _ ≤ μ U := measure_mono (iUnion₂_subset hsub)

noncomputable def parallelTestCount {L Ω : Type*} (s : Finset L)
    (D : L → Set Ω) (ω : Ω) : ℝ≥0∞ :=
  ∑ l ∈ s, (D l).indicator (fun _ => (1 : ℝ≥0∞)) ω

theorem parallelTestCount_eq {L Ω : Type*} (s : Finset L) (D : L → Set Ω) (ω : Ω) :
    parallelTestCount s D ω = ((@Finset.filter L (fun l => ω ∈ D l) (Classical.decPred _) s).card : ℝ≥0∞) := by
  classical
  unfold parallelTestCount
  simp only [Set.indicator]
  rw [← Finset.sum_filter]
  simp [nsmul_eq_mul]

theorem parallelTestCount_mean {L Ω : Type*} [MeasurableSpace Ω]
    (s : Finset L) (D : L → Set Ω) (μ : Measure Ω)
    (hm : ∀ l ∈ s, MeasurableSet (D l)) :
    (∫⁻ ω, parallelTestCount s D ω ∂μ) = ∑ l ∈ s, μ (D l) := by
  unfold parallelTestCount
  rw [lintegral_finset_sum s (fun l hl => measurable_const.indicator (hm l hl))]
  apply Finset.sum_congr rfl
  intro l hl
  rw [lintegral_indicator (hm l hl)]
  simp

theorem parallelTestCount_bad_mass {L Ω : Type*} [MeasurableSpace Ω]
    (s : Finset L) (D : L → Set Ω) (μ : Measure Ω)
    (hm : ∀ l ∈ s, MeasurableSet (D l)) (N : ℝ≥0∞) :
    N * μ {ω | N ≤ parallelTestCount s D ω} ≤ ∑ l ∈ s, μ (D l) := by
  rw [← parallelTestCount_mean s D μ hm]
  apply mul_meas_ge_le_lintegral
  exact Finset.measurable_sum s (fun l hl => measurable_const.indicator (hm l hl))

/-- A parallel test on an occupied family counts every candidate in a
single dyadic parent: only the support masks and geometry are needed
to turn the test cardinal inequality into the required finite witness. -/
theorem parallelTest_witness_of_mass {L Ω X E : Type*} [Fintype L] [DecidableEq L]
    [MeasurableSpace Ω] [MeasurableSpace X] [NormedAddCommGroup E]
    (μ : Measure Ω) (ν : L → Measure X)
    (w : Ω → ℝ) (b : L → Ω → X → ℂ)
    (s : Finset L) (a : L) (point : L → E) {P : Type*} (parent : L → P)
    (B : Ω → L → E) (cap : Set Ω)
    {R W : ℝ} {H : ℕ}
    (hcap : ∀ᵐ z ∂μ.prod (ν a), 0 < w z.1 → b a z.1 z.2 ≠ 0 → z.1 ∈ cap)
    (hmask : ∀ ω x, 0 < w ω → b a ω x ≠ 0 →
      (@Finset.filter L (fun l => dist (point l) (point a) ≤ R ∧ ‖B ω l - B ω a‖ ≤ W) (Classical.decPred _) s).card ≤ H)
    (hparent : ∀ l, parent l = parent a → l ∈ s ∧ dist (point l) (point a) ≤ R)
    (hp : 0 < incidenceMass (μ := μ) (ν := ν a) w (b a)) :
    ∃ ω ∈ cap, ∃ allowed : Finset L, allowed.card ≤ H ∧
      (∀ l, parent l = parent a → ‖B ω l - B ω a‖ ≤ W → l ∈ allowed) := by
  classical
  obtain ⟨⟨ω,x⟩,hws,hw,hb⟩ := has_witness_in_of_incidenceMass_pos w (b a)
    {z | 0 < w z.1 → b a z.1 z.2 ≠ 0 → z.1 ∈ cap} hcap hp
  refine ⟨ω,hws hw hb,@Finset.filter L (fun l => dist (point l) (point a) ≤ R ∧
    ‖B ω l - B ω a‖ ≤ W) (Classical.decPred _) s,hmask ω x hw hb,?_⟩
  intro l hl hdiff
  exact (@Finset.mem_filter L _ (Classical.decPred _) s l).mpr ⟨(hparent l hl).1,(hparent l hl).2,hdiff⟩

/-- For each nonself candidate, the actual two-cap implication supplies
the angular measure bound directly; the self term is counted separately.
The domain of directions may be any measurable subprobability. -/
theorem parallelTestCount_twoCap_mean {L E : Type*}
    [NormedAddCommGroup E] [MeasurableSpace E]
    (s : Finset L) (D : L → Set E) (μ : Measure E)
    (hm : ∀ l ∈ s, MeasurableSet (D l))
    (q : L → E) (radius : L → ℝ) (bound : L → ℝ≥0∞)
    (hcap : ∀ l ∈ s, D l ⊆ closedBall (q l) (radius l) ∪ closedBall (-q l) (radius l))
    (hbound : ∀ l ∈ s, μ (closedBall (q l) (radius l)) + μ (closedBall (-q l) (radius l)) ≤ bound l)
    (N : ℝ≥0∞) :
    N * μ {ω | N ≤ parallelTestCount s D ω} ≤ ∑ l ∈ s, bound l := by
  apply (parallelTestCount_bad_mass s D μ hm N).trans
  apply Finset.sum_le_sum
  intro l hl
  exact ((measure_mono (hcap l hl)).trans (measure_union_le _ _)).trans (hbound l hl)



/-- The diagonal direction is not charged a two-cap bound: it contributes
at most the total direction mass, while nonself candidates are charged
only their two spherical cap masses. -/
theorem parallelTestCount_twoCap_mean_with_self {L E : Type*} [DecidableEq L]
    [NormedAddCommGroup E] [MeasurableSpace E]
    (s : Finset L) (a : L) (ha : a ∈ s) (D : L → Set E) (μ : Measure E)
    (hm : ∀ l ∈ s, MeasurableSet (D l))
    (q : L → E) (radius : L → ℝ) (bound : L → ℝ≥0∞)
    (hcap : ∀ l ∈ s.erase a, D l ⊆ closedBall (q l) (radius l) ∪ closedBall (-q l) (radius l))
    (hbound : ∀ l ∈ s.erase a,
      μ (closedBall (q l) (radius l)) + μ (closedBall (-q l) (radius l)) ≤ bound l)
    (N : ℝ≥0∞) :
    N * μ {ω | N ≤ parallelTestCount s D ω} ≤ μ univ + ∑ l ∈ s.erase a, bound l := by
  apply (parallelTestCount_bad_mass s D μ hm N).trans
  rw [← Finset.sum_erase_add _ _ ha,add_comm]
  apply add_le_add (measure_mono (subset_univ _))
  apply Finset.sum_le_sum
  intro l hl
  exact ((measure_mono (hcap l hl)).trans (measure_union_le _ _)).trans (hbound l hl)

/-- The geometric witness radius follows automatically from the actual
dyadic cube indices, including negative coordinates. -/
theorem retainedGrid_same_parent_radius {E : Type} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] [FiniteDimensional ℝ E]
    {d : ℕ} (b : OrthonormalBasis (Fin d) ℝ E) (o : E) {h : ℝ} (hh : 0 < h)
    (l : ℕ) (z w : Fin d → ℤ)
    (hp : (fun i => z i / (2:ℤ)^l) = (fun i => w i / (2:ℤ)^l))
    {R : ℝ} (hR : Real.sqrt d * (h*(2:ℝ)^l) ≤ R) :
    dist (retainedGridCenter b o h z) (retainedGridCenter b o h w) ≤ R :=
  (retainedGrid_dyadic_parent_diameter b o hh z w l (fun i => congrFun hp i)).trans hR


/-- The hypothesis hcount for the actual retained degree now follows from
nonzero weighted symbol mass, the pointwise anchor's parallel mask, and
the true translated lattice geometry. Only an actual test needs to be
certified on the nonzero mask; no witness set is assumed. -/
theorem actualRetained_count_of_mask
    {L A X : Type*} {E : Type} [Fintype L] [DecidableEq L]
    [MeasurableSpace A] [MeasurableSpace X] [NormedAddCommGroup A]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [FiniteDimensional ℝ E] {d : ℕ}
    (basis : OrthonormalBasis (Fin d) ℝ E) (o : E) {h : ℝ} (hh : 0 < h)
    (grid : L → Fin d → ℤ) (point : L → E)
    (level : ℕ) {e : ℝ} (g : A → E) (ψ : ℝ × (E × E) → ℝ)
    (hcent : ∀ a, e • point a = retainedGridCenter basis o h (grid a))
    (μ : Measure A) (ν : L → Measure X) (w : A → ℝ) (b : L → A → X → ℂ)
    (cap : Set A) (w₀ : A) {δ R W : ℝ} {H : ℕ}
    (hR : Real.sqrt d * (h*(2:ℝ)^level) ≤ R)
    (hcap : ∀ a, ∀ᵐ z ∂μ.prod (ν a), 0 < w z.1 → b a z.1 z.2 ≠ 0 →
      z.1 ∈ cap ∧ ‖z.1-w₀‖ ≤ δ)
    (hmask : ∀ a ω x, 0 < w ω → b a ω x ≠ 0 →
      (@Finset.filter L (fun l => dist (e • point l) (e • point a) ≤ R ∧
        ‖(e • retainedAngular ψ (e,(g ω,point l)) : E) -
          e • retainedAngular ψ (e,(g ω,point a))‖ ≤ W) (Classical.decPred _) Finset.univ).card ≤ H) :
    ∀ a, 0 < incidenceMass (μ := μ) (ν := ν a) w (b a) →
      ∃ ω ∈ cap, ‖ω-w₀‖ ≤ δ ∧ ∃ allowed : Finset L, allowed.card ≤ H ∧
        (∀ l, (fun i => grid l i / (2:ℤ)^level) = (fun i => grid a i / (2:ℤ)^level) →
          ‖(e • retainedAngular ψ (e,(g ω,point l)) : E) -
            e • retainedAngular ψ (e,(g ω,point a))‖ ≤ W → l ∈ allowed) := by
  intro a ha
  obtain ⟨ω,hω,allowed,hcard,hallowed⟩ := parallelTest_witness_of_mass μ ν w b
    Finset.univ a (fun l => e • point l) (fun l i => grid l i / (2:ℤ)^level)
    (fun ω l => e • retainedAngular ψ (e,(g ω,point l)))
    {ω | ω ∈ cap ∧ ‖ω-w₀‖ ≤ δ} (hcap a) (hmask a)
    (fun l hl => ⟨Finset.mem_univ _,by
      change dist (e • point l) (e • point a) ≤ R
      rw [hcent l,hcent a]
      exact retainedGrid_same_parent_radius basis o hh level _ _ hl hR⟩) ha
  exact ⟨ω,hω.1,hω.2,allowed,hcard,hallowed⟩


end Falconer
