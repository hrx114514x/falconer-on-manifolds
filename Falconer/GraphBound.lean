import Mathlib.Tactic
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Finite degree bounds

The finite row/column accounting in `geo_eikonal/geodesic.md`, §4.
These inequalities take the degree bounds as hypotheses; they do not prove
the geometric pruning estimate.
-/

namespace Falconer
open scoped BigOperators

/-- Weighted Schur bound in arithmetic-mean form, with separate row and column caps. -/
theorem two_mul_sum_weighted_products_le {ι κ : Type*}
    (s : Finset ι) (t : Finset κ) (w : ι → κ → ℝ) (a : ι → ℝ) (b : κ → ℝ)
    (R C : ℝ) (hw : ∀ i ∈ s, ∀ j ∈ t, 0 ≤ w i j)
    (hR : ∀ i ∈ s, (∑ j ∈ t, w i j) ≤ R)
    (hC : ∀ j ∈ t, (∑ i ∈ s, w i j) ≤ C) :
    2 * (∑ i ∈ s, ∑ j ∈ t, w i j * (a i * b j)) ≤
      R * (∑ i ∈ s, a i ^ 2) + C * (∑ j ∈ t, b j ^ 2) := by
  have hr : (∑ i ∈ s, ∑ j ∈ t, w i j * a i ^ 2) ≤ R * (∑ i ∈ s, a i ^ 2) := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i hi
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (hR i hi) (sq_nonneg _)
  have hc : (∑ i ∈ s, ∑ j ∈ t, w i j * b j ^ 2) ≤ C * (∑ j ∈ t, b j ^ 2) := by
    rw [Finset.sum_comm, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j hj
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (hC j hj) (sq_nonneg _)
  calc
    _ = ∑ i ∈ s, ∑ j ∈ t, w i j * (2 * a i * b j) := by
      simp only [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      ring
    _ ≤ ∑ i ∈ s, ∑ j ∈ t, w i j * (a i ^ 2 + b j ^ 2) := by
      refine Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun j hj => ?_
      apply mul_le_mul_of_nonneg_left _ (hw i hi j hj)
      nlinarith [sq_nonneg (a i - b j)]
    _ = (∑ i ∈ s, ∑ j ∈ t, w i j * a i ^ 2) +
        (∑ i ∈ s, ∑ j ∈ t, w i j * b j ^ 2) := by
      simp only [mul_add, Finset.sum_add_distrib]
    _ ≤ _ := add_le_add hr hc

/-- Sum of absolute row/column products over the retained edges of the graph. -/
theorem two_mul_sum_incident_abs_products_le {ι κ : Type*}
    (s : Finset ι) (t : Finset κ) (Adj : ι → κ → Prop) [DecidableRel Adj]
    (a : ι → ℝ) (b : κ → ℝ) (R C : ℕ)
    (hR : ∀ i ∈ s, (t.filter (Adj i)).card ≤ R)
    (hC : ∀ j ∈ t, (s.filter (fun i => Adj i j)).card ≤ C) :
    2 * (∑ i ∈ s, ∑ j ∈ t.filter (Adj i), |a i| * |b j|) ≤
      (R : ℝ) * (∑ i ∈ s, a i ^ 2) + (C : ℝ) * (∑ j ∈ t, b j ^ 2) := by
  let w (i : ι) (j : κ) : ℝ := if Adj i j then 1 else 0
  have hR' : ∀ i ∈ s, (∑ j ∈ t, w i j) ≤ (R : ℝ) := by
    intro i hi
    calc
      _ = ∑ j ∈ t.filter (Adj i), (1 : ℝ) := by rw [Finset.sum_filter]
      _ = ((t.filter (Adj i)).card : ℝ) := by simp
      _ ≤ _ := by exact_mod_cast (hR i hi)
  have hC' : ∀ j ∈ t, (∑ i ∈ s, w i j) ≤ (C : ℝ) := by
    intro j hj
    calc
      _ = ∑ i ∈ s.filter (fun i => Adj i j), (1 : ℝ) := by rw [Finset.sum_filter]
      _ = ((s.filter (fun i => Adj i j)).card : ℝ) := by simp
      _ ≤ _ := by exact_mod_cast (hC j hj)
  have h := two_mul_sum_weighted_products_le s t w (fun i => |a i|) (fun j => |b j|)
    R C (by intro i hi j hj; dsimp [w]; split <;> norm_num) hR' hC'
  simpa only [Finset.sum_filter, w, ite_mul, one_mul, zero_mul, sq_abs] using h

/-- Count candidate pairs by choosing the first endpoint, then bounding
each compatible fiber for the second endpoint. -/
theorem cardinal_le_of_bounded_candidate_fibers {U V : Type*} [DecidableEq V]
    (pairs : Finset U) (first : U → V) (candidates : Finset V) (K : ℕ)
    (hMaps : ∀ x ∈ pairs, first x ∈ candidates)
    (hFiber : ∀ y ∈ candidates, (pairs.filter (fun x => first x = y)).card ≤ K) :
    pairs.card ≤ candidates.card * K := by
  have hm : pairs.toSet.MapsTo first candidates := by simpa [Set.MapsTo] using hMaps
  rw [Finset.card_eq_sum_card_fiberwise hm]
  calc
    _ ≤ ∑ _y ∈ candidates, K := Finset.sum_le_sum hFiber
    _ = _ := by simp

/-- If we may start at either endpoint, the better of the two candidate
counts suffices. No assumption of symmetry of the actual graph is needed. -/
theorem cardinal_le_of_either_candidate_projection {U V W : Type*}
    [DecidableEq V] [DecidableEq W]
    (pairs : Finset U) (first : U → V) (second : U → W)
    (V₀ : Finset V) (W₀ : Finset W) (K : ℕ)
    (hV : ∀ x ∈ pairs, first x ∈ V₀) (hW : ∀ x ∈ pairs, second x ∈ W₀)
    (hFV : ∀ y ∈ V₀, (pairs.filter (fun x => first x = y)).card ≤ K)
    (hFW : ∀ y ∈ W₀, (pairs.filter (fun x => second x = y)).card ≤ K) :
    pairs.card ≤ min V₀.card W₀.card * K := by
  rcases le_total V₀.card W₀.card with h | h
  · rw [min_eq_left h]
    exact cardinal_le_of_bounded_candidate_fibers pairs first V₀ K hV hFV
  · rw [min_eq_right h]
    exact cardinal_le_of_bounded_candidate_fibers pairs second W₀ K hW hFW

/-- An axis-parallel grid box of side length `n` contains at most `n^d`
distinct integer centers. This is the discrete counting step after applying
an inverse Lipschitz bound; no geometric size bound is asserted here. -/
theorem card_grid_box_le {d n : ℕ} (s : Finset (Fin d → ℤ)) (lo : Fin d → ℤ)
    (h : ∀ x ∈ s, ∀ i, lo i ≤ x i ∧ x i < lo i + (n : ℤ)) :
    s.card ≤ n ^ d := by
  classical
  let f : ↥s → Fin d → Fin n := fun x i =>
    ⟨(x.val i - lo i).toNat, by
      have hh := h x.val x.property i
      omega⟩
  have hf : Function.Injective f := by
    intro x y he
    apply Subtype.ext
    funext i
    have hx := h x.val x.property i
    have hy := h y.val y.property i
    have hi := congrArg (fun z : Fin d → Fin n => (z i).val) he
    change (x.val i - lo i).toNat = (y.val i - lo i).toNat at hi
    omega
  simpa using Fintype.card_le_of_injective f hf

/-- A fiber whose distinct retained second centers lie within coordinate
distance `k` of the center of any one of its members has at most
`(2*k+1)^d` members. The first-projection count can then be paid only once. -/
theorem cardinal_le_of_grid_fibers {U V : Type*} [DecidableEq V] {d : ℕ}
    (pairs : Finset U) (first : U → V) (grid : U → Fin d → ℤ)
    (candidates : Finset V) (k : ℕ)
    (hMaps : ∀ x ∈ pairs, first x ∈ candidates)
    (hGridInj : ∀ y ∈ candidates, Set.InjOn grid
      (pairs.filter (fun x => first x = y)).toSet)
    (hClose : ∀ x ∈ pairs, ∀ x' ∈ pairs, first x = first x' →
      ∀ i, |grid x i - grid x' i| ≤ (k : ℤ)) :
    pairs.card ≤ candidates.card * (2 * k + 1) ^ d := by
  classical
  apply cardinal_le_of_bounded_candidate_fibers pairs first candidates _ hMaps
  intro y hy
  let fiber := pairs.filter (fun x => first x = y)
  change fiber.card ≤ (2 * k + 1) ^ d
  by_cases hne : fiber.Nonempty
  · obtain ⟨x₀, hx₀⟩ := hne
    rw [← Finset.card_image_of_injOn (hGridInj y hy)]
    apply card_grid_box_le (fiber.image grid) (fun i => grid x₀ i - (k : ℤ))
    intro q hq i
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hq
    have hx' := Finset.mem_filter.mp hx
    have h0 := Finset.mem_filter.mp hx₀
    have hgap := abs_le.mp (hClose x hx'.1 x₀ h0.1 (hx'.2.trans h0.2.symm) i)
    push_cast
    omega
  · simp [Finset.not_nonempty_iff_eq_empty.mp hne]

end Falconer
