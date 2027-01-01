import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! All-scale accounting for the radial bootstrap. Scale improvement itself
is an input: the same original pair set is retained at each tested scale.
No repeated renormalization, measurable pin choice, or new incidence
hypothesis is needed for these closing estimates. -/
open Set MeasureTheory
open scoped ENNReal BigOperators
namespace Falconer
noncomputable section

theorem radial_common_scale_loss {a e : ℝ} (ha : 0 ≤ a) (he : 0 ≤ e)
    (N M : ℕ) (hM : a*N ≤ M) :
    (2:ℝ)^(a*e*N/2) ≤ (2:ℝ)^(e*M) := by
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  have h := mul_le_mul_of_nonneg_right hM he
  have h0 : 0 ≤ a*e*(N:ℝ) := by positivity
  nlinarith

theorem radial_geometric_deletion_sum (m n : ℕ) (q C : ℝ≥0∞) :
    (∑ k ∈ Finset.Icc m n, C*q^k) ≤ C*q^m*(1-q)⁻¹ := by
  calc
    _ = ∑ k ∈ Finset.Icc m n, C*q^m*q^(k-m) := by
      apply Finset.sum_congr rfl
      intro k hk
      rw [mul_assoc, ← pow_add, Nat.add_sub_of_le (Finset.mem_Icc.mp hk).1]
    _ = C*q^m * ∑ k ∈ Finset.Icc m n, q^(k-m) := by rw [Finset.mul_sum]
    _ ≤ C*q^m * (∑' k : ℕ, q^k) := by
      apply mul_le_mul_left'
      classical
      let f : ℕ → ℕ := fun k => k-m
      have hinj : Set.InjOn f (↑(Finset.Icc m n) : Set ℕ) := by
        intro a ha b hb hab
        simp only [f] at hab
        have ha' := (Finset.mem_Icc.mp ha).1
        have hb' := (Finset.mem_Icc.mp hb).1
        omega
      rw [← Finset.sum_image hinj]
      exact ENNReal.sum_le_tsum _
    _ = _ := by rw [ENNReal.tsum_geometric]

/-- Actual intersection of scale-wise good pairs. The comparison
measure is always the original measure. -/
def radialAllScaleGood {X : Type*} (Γ : Set X) (D : ℕ → Set X) (m n : ℕ) : Set X :=
  Γ \ ⋃ k ∈ Finset.Icc m n, D k

theorem radialAllScaleGood_measurable {X : Type*} [MeasurableSpace X]
    {Γ : Set X} (hΓ : MeasurableSet Γ) (D : ℕ → Set X)
    (m n : ℕ) (hD : ∀ k, MeasurableSet (D k)) :
    MeasurableSet (radialAllScaleGood Γ D m n) := by
  exact hΓ.diff (Finset.measurableSet_biUnion _ fun k _ => hD k)

theorem radialAllScaleGood_subset {X : Type*} (Γ : Set X) (D : ℕ → Set X)
    (m n : ℕ) :
    radialAllScaleGood Γ D m n ⊆ Γ := diff_subset

theorem radialAllScaleGood_avoids {X : Type*} (Γ : Set X) (D : ℕ → Set X)
    (m n k : ℕ) (hk : k ∈ Finset.Icc m n) :
    radialAllScaleGood Γ D m n ⊆ Γ \ D k := by
  intro x hx
  exact ⟨hx.1, fun hd => hx.2 (mem_iUnion.mpr ⟨k,mem_iUnion.mpr ⟨hk,hd⟩⟩)⟩

theorem radialAllScaleGood_loss {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (Γ : Set X) (D : ℕ → Set X)
    (m n : ℕ) (C q : ℝ≥0∞)
    (hD : ∀ k ∈ Finset.Icc m n, μ (D k) ≤ C*q^k) :
    μ (Γ \ radialAllScaleGood Γ D m n) ≤ C*q^m*(1-q)⁻¹ := by
  have hs : Γ \ radialAllScaleGood Γ D m n ⊆ ⋃ k ∈ Finset.Icc m n, D k := by
    intro x hx
    by_contra h
    exact hx.2 ⟨hx.1,h⟩
  exact ((measure_mono hs).trans (measure_biUnion_finset_le _ _)).trans
    ((Finset.sum_le_sum hD).trans (radial_geometric_deletion_sum m n q C))

/-- A whole cap at radius larger than the covered finest starting
scale is bounded simply by total subprobability mass. -/
theorem radial_large_radius_slack {r e q : ℝ} (N M : ℕ)
    (hq : 0 ≤ q) (hr : (2:ℝ)^(-(M:ℝ)) ≤ r) (he : q*M ≤ e*N) :
    1 ≤ (2:ℝ)^(e*N)*r^q := by
  have h₁ : ((2:ℝ)^(-(M:ℝ)))^q ≤ r^q :=
    Real.rpow_le_rpow (by positivity) hr hq
  have h₂ : 1 ≤ (2:ℝ)^(e*N)*(2:ℝ)^(-(M:ℝ)*q) := by
    rw [← Real.rpow_add (by norm_num : (0:ℝ)<2), ← Real.rpow_zero (2:ℝ)]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by nlinarith)
  rw [show (2:ℝ)^(-(M:ℝ)*q) = ((2:ℝ)^(-(M:ℝ)))^q from Real.rpow_mul (by norm_num) _ _] at h₂
  exact h₂.trans (mul_le_mul_of_nonneg_left h₁ (by positivity))

theorem radial_large_radius_measure {W : Type*} [MeasurableSpace W]
    (ν : Measure W) (A : Set W) (hν : ν univ ≤ 1) {r e q : ℝ} (N M : ℕ)
    (hq : 0 ≤ q) (hr : (2:ℝ)^(-(M:ℝ)) ≤ r) (he : q*M ≤ e*N) :
    ν A ≤ ENNReal.ofReal ((2:ℝ)^(e*N)*r^q) :=
  ((measure_mono (subset_univ A)).trans hν).trans
    (by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (radial_large_radius_slack N M hq hr he))

/-- Increasing exponent closure at any fixed finite-resolution radius.
The exponent gap is absorbed by the available loss slack. -/
theorem radial_exponent_closure {r q τ e₁ e₂ : ℝ} (N : ℕ)
    (hr : (2:ℝ)^(-(N:ℝ)) ≤ r) (hq : q ≤ τ) (he : τ-q ≤ e₂-e₁) :
    (2:ℝ)^(e₁*N)*r^q ≤ (2:ℝ)^(e₂*N)*r^τ := by
  have hrp : 0 < r := (by positivity : 0 < (2:ℝ)^(-(N:ℝ))).trans_le hr
  have hpow : (2:ℝ)^(-(N:ℝ)*(τ-q)) ≤ r^(τ-q) := by
    rw [Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2)]
    exact Real.rpow_le_rpow (by positivity) hr (sub_nonneg.mpr hq)
  have hbudget : (2:ℝ)^(e₁*N) ≤ (2:ℝ)^(e₂*N)*(2:ℝ)^(-(N:ℝ)*(τ-q)) := by
    rw [← Real.rpow_add (by norm_num : (0:ℝ)<2)]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (by nlinarith [mul_nonneg (sub_nonneg.mpr he) (Nat.cast_nonneg (α:=ℝ) N)])
  calc
    _ ≤ ((2:ℝ)^(e₂*N)*(2:ℝ)^(-(N:ℝ)*(τ-q)))*r^q :=
      mul_le_mul_of_nonneg_right hbudget (by positivity)
    _ ≤ ((2:ℝ)^(e₂*N)*r^(τ-q))*r^q :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow (by positivity)) (by positivity)
    _ = _ := by rw [mul_assoc, ← Real.rpow_add hrp, sub_add_cancel]


/-- Enlarging a radius to the next dyadic scale contributes only 2^q,
which fits the prescribed loss slack for sufficiently large N. -/
theorem radial_dyadic_enlargement {r R q e₁ e₂ : ℝ} (N : ℕ)
    (hr : 0 < r) (hq : 0 ≤ q) (hR : R ≤ 2*r) (hRp : 0 ≤ R)
    (he : e₁*(N:ℝ) + q ≤ e₂*N) :
    (2:ℝ)^(e₁*N)*R^q ≤ (2:ℝ)^(e₂*N)*r^q := by
  calc
    _ ≤ (2:ℝ)^(e₁*N)*(2*r)^q := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow hRp hR hq) (by positivity)
    _ = (2:ℝ)^(e₁*(N:ℝ)+q)*r^q := by
      rw [Real.mul_rpow (by norm_num) hr.le, ← mul_assoc, ← Real.rpow_add (by norm_num)]
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_exponent_le (by norm_num) he) (by positivity)

/-- On an actual retained set, a cap test that held on a larger
scale-specific good set remains valid, without changing the law. -/
theorem radial_surviving_cap_bound {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (Γ : Set X) (D : ℕ → Set X) (m n k : ℕ)
    (hk : k ∈ Finset.Icc m n) (A : Set X) (B : ℝ≥0∞)
    (h : μ ((Γ \ D k) ∩ A) ≤ B) :
    μ (radialAllScaleGood Γ D m n ∩ A) ≤ B := by
  exact (measure_mono (inter_subset_inter_left _ (radialAllScaleGood_avoids Γ D m n k hk))).trans h

/-- Explicit geometric tail constant is finite for genuine power-small
deletions (q<1) and finite prefactor. -/
theorem radial_geometric_tail_finite (q C : ℝ≥0∞) (hq : q < 1)
    (hC : C < ⊤) (m : ℕ) : C*q^m*(1-q)⁻¹ < ⊤ := by
  exact ENNReal.mul_lt_top (ENNReal.mul_lt_top hC (ENNReal.pow_lt_top (hq.trans ENNReal.one_lt_top)))
    (ENNReal.inv_lt_top.mpr (tsub_pos_iff_lt.mpr hq))


theorem radial_dyadic_depth_succ (k : ℕ) :
    (2:ℝ)^(-(k:ℝ)) = 2*(2:ℝ)^(-((k+1:ℕ):ℝ)) := by
  calc
    _ = (2:ℝ)^(1-((k+1:ℕ):ℝ)) := by congr 1; push_cast; ring
    _ = _ := by rw [sub_eq_add_neg, Real.rpow_add (by norm_num : (0:ℝ)<2),Real.rpow_one]

/-- For every radius in the finite interval, one of the tested scales
enlarges it by at most two, even at the finest radius. -/
theorem radial_find_enlarged_depth {m n : ℕ} (hmn : m ≤ n) {r : ℝ}
    (hr : (2:ℝ)^(-(n:ℝ)) ≤ r) (hr' : r ≤ (2:ℝ)^(-(m:ℝ))) :
    ∃ k ∈ Finset.Icc m n, r ≤ (2:ℝ)^(-(k:ℝ)) ∧
      (2:ℝ)^(-(k:ℝ)) ≤ 2*r := by
  induction n,hmn using Nat.le_induction with
  | base =>
      have h := hr.antisymm hr'
      exact ⟨m,by simp,hr',by rw [h]; linarith [le_trans (by positivity : 0 ≤ (2:ℝ)^(-(m:ℝ))) hr]⟩
  | succ n hn ih =>
      by_cases h : (2:ℝ)^(-(n:ℝ)) ≤ r
      · obtain ⟨k,hk,h₁,h₂⟩ := ih h
        exact ⟨k,Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hk).1,
          (Finset.mem_Icc.mp hk).2.trans (Nat.le_succ n)⟩,h₁,h₂⟩
      · exact ⟨n,Finset.mem_Icc.mpr ⟨hn,Nat.le_succ n⟩,
          (lt_of_not_ge h).le,by rw [radial_dyadic_depth_succ]; linarith⟩

/-- Actual all-radius conclusion of the finite dyadic estimates.
No loss for discarded mass is assumed here: the geometric deletion
lemma separately accounts for the original retained set. -/
theorem radial_all_radius_cap {W : Type*} [PseudoMetricSpace W] [MeasurableSpace W]
    (ν : Measure W) (hν : ν univ ≤ 1) {m n : ℕ} (hmn : m ≤ n)
    {q e₁ e₂ : ℝ} (hq : 0 ≤ q) (hlarge : q*m ≤ e₂*n)
    (hslack : e₁*n+q ≤ e₂*n)
    (hcap : ∀ k ∈ Finset.Icc m n, ∀ w : W,
      ν (Metric.closedBall w ((2:ℝ)^(-(k:ℝ)))) ≤
        ENNReal.ofReal ((2:ℝ)^(e₁*n)*((2:ℝ)^(-(k:ℝ)))^q))
    (w : W) {r : ℝ} (hr : (2:ℝ)^(-(n:ℝ)) ≤ r) :
    ν (Metric.closedBall w r) ≤ ENNReal.ofReal ((2:ℝ)^(e₂*n)*r^q) := by
  by_cases h : (2:ℝ)^(-(m:ℝ)) ≤ r
  · exact radial_large_radius_measure ν _ hν n m hq h hlarge
  · obtain ⟨k,hk,hlo,hhi⟩ := radial_find_enlarged_depth hmn hr (lt_of_not_ge h).le
    have hrp : 0 < r := (by positivity : 0 < (2:ℝ)^(-(n:ℝ))).trans_le hr
    exact ((measure_mono (Metric.closedBall_subset_closedBall hlo)).trans (hcap k hk w)).trans
      (ENNReal.ofReal_le_ofReal (radial_dyadic_enlargement n hrp hq hhi (by positivity) hslack))

end
end Falconer
