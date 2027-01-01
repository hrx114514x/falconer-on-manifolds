import Mathlib.MeasureTheory.Measure.MeasureSpace
import Mathlib.Tactic

/-! Low child mass and low class-density exclusions in the radial
witness tree. Only witness sets are discarded; all later comparison
masses remain those of the original measure and class. -/
open Set MeasureTheory
open scoped ENNReal BigOperators
namespace Falconer
noncomputable section

variable {X P I : Type*} [MeasurableSpace X]

/-- Among at most D children of a parent, the union of those below
epsilon/D times the full parent's mass pays epsilon times that mass.
No disjointness or actual restriction is needed for this local estimate. -/
theorem originalChild_lowMass_union
    (μ : Measure X) (s : Finset I) (Q : I → Set X) (U : Set X)
    (ε : ℝ≥0∞) (D : ℕ) (hD : 0 < D) (hc : s.card ≤ D) :
    μ (⋃ i ∈ s.filter (fun i => μ (Q i) < ε*μ U/(D:ℝ≥0∞)), Q i) ≤ ε*μ U := by
  classical
  let bad := s.filter (fun i => μ (Q i) < ε*μ U/(D:ℝ≥0∞))
  have hcard : (bad.card:ℝ≥0∞) ≤ (D:ℝ≥0∞) :=
    Nat.cast_le.mpr ((Finset.card_filter_le _ _).trans hc)
  have hcast : (D:ℝ≥0∞) ≠ 0 := by exact_mod_cast hD.ne'
  calc
    _ ≤ ∑ i ∈ bad, μ (Q i) := measure_biUnion_finset_le _ _
    _ ≤ ∑ _i ∈ bad, ε*μ U/(D:ℝ≥0∞) := Finset.sum_le_sum fun i hi =>
      (Finset.mem_filter.mp hi).2.le
    _ = (bad.card:ℝ≥0∞)*(ε*μ U/(D:ℝ≥0∞)) := by simp [nsmul_eq_mul]
    _ ≤ (D:ℝ≥0∞)*(ε*μ U/(D:ℝ≥0∞)) := mul_le_mul_right' hcard _
    _ = _ := by
      rw [mul_comm, ENNReal.div_mul_cancel hcast (by simp)]

/-- The full parent masses sum to at most the original total mass
when their measurable cells are disjoint. -/
theorem originalParent_sum_mass
    (μ : Measure X) (P₀ : Finset P) (Q : P → Set X)
    (hm : ∀ i ∈ P₀, MeasurableSet (Q i))
    (hd : PairwiseDisjoint (↑P₀ : Set P) Q) :
    ∑ i ∈ P₀, μ (Q i) ≤ μ univ := by
  rw [← measure_biUnion_finset hd hm]
  exact measure_mono (subset_univ _)

/-- A low-density class witness deletion never changes the original
class law used to evaluate a remaining witness. For this one class and
one depth it costs at most epsilon times the original total mass. -/
theorem originalClass_lowDensity_union
    (μ : Measure X) (P₀ : Finset P) (Q : P → Set X) (C : Set X)
    (ε : ℝ≥0∞)
    (hm : ∀ i ∈ P₀, MeasurableSet (Q i))
    (hd : PairwiseDisjoint (↑P₀ : Set P) Q) :
    μ (⋃ i ∈ P₀.filter (fun i => μ (Q i ∩ C) < ε*μ (Q i)), Q i ∩ C) ≤
      ε * μ univ := by
  classical
  let bad := P₀.filter (fun i => μ (Q i ∩ C) < ε*μ (Q i))
  calc
    _ ≤ ∑ i ∈ bad, μ (Q i ∩ C) := measure_biUnion_finset_le _ _
    _ ≤ ∑ i ∈ bad, ε*μ (Q i) := Finset.sum_le_sum fun i hi => (Finset.mem_filter.mp hi).2.le
    _ = ε * ∑ i ∈ bad, μ (Q i) := by rw [Finset.mul_sum]
    _ ≤ ε * ∑ i ∈ P₀, μ (Q i) := mul_le_mul_left'
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => zero_le _)) _
    _ ≤ _ := mul_le_mul_left' (originalParent_sum_mass μ P₀ Q hm hd) _

/-- The actual global low child deletion at a given pair of depths,
counting the full original masses under the parent partition. -/
theorem originalChild_global_lowMass
    (μ : Measure X) (P₀ : Finset P) (Q : P → Set X)
    (children : P → Finset I) (child : I → Set X)
    (ε : ℝ≥0∞) (D : ℕ) (hD : 0 < D)
    (hc : ∀ p ∈ P₀, (children p).card ≤ D)
    (hm : ∀ i ∈ P₀, MeasurableSet (Q i))
    (hd : PairwiseDisjoint (↑P₀ : Set P) Q) :
    μ (⋃ p ∈ P₀, ⋃ i ∈ (children p).filter
        (fun i => μ (child i) < ε*μ (Q p)/(D:ℝ≥0∞)), child i) ≤ ε*μ univ := by
  classical
  calc
    _ ≤ ∑ p ∈ P₀, μ (⋃ i ∈ (children p).filter
        (fun i => μ (child i) < ε*μ (Q p)/(D:ℝ≥0∞)), child i) := measure_biUnion_finset_le _ _
    _ ≤ ∑ p ∈ P₀, ε*μ (Q p) := Finset.sum_le_sum fun p hp =>
      originalChild_lowMass_union μ (children p) child (Q p) ε D hD (hc p hp)
    _ = ε*∑ p ∈ P₀, μ (Q p) := by rw [Finset.mul_sum]
    _ ≤ _ := mul_le_mul_left' (originalParent_sum_mass μ P₀ Q hm hd) _

/-- All finitely many depth pairs or class/depth labels can be
excluded at once, at most cardinality times epsilon. -/
theorem originalWitness_union_payment {J : Type*}
    (μ : Measure X) (J₀ : Finset J) (bad : J → Set X) (ε : ℝ≥0∞)
    (hbad : ∀ j ∈ J₀, μ (bad j) ≤ ε * μ univ) :
    μ (⋃ j ∈ J₀, bad j) ≤ (J₀.card:ℝ≥0∞) * ε * μ univ := by
  calc
    _ ≤ ∑ j ∈ J₀, μ (bad j) := measure_biUnion_finset_le _ _
    _ ≤ ∑ _j ∈ J₀, ε*μ univ := Finset.sum_le_sum hbad
    _ = _ := by simp [nsmul_eq_mul,mul_assoc]

end
end Falconer
