import Mathlib.Tactic
import Mathlib.Data.Finset.Prod
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-! Deterministic second selection and three-walk count in the
edge-preserving finite Balog–Szemerédi–Gowers argument. -/
namespace Falconer
noncomputable section
open scoped BigOperators

variable {X Y : Type*} [DecidableEq X] [DecidableEq Y]

def bsgEdges (A : Finset X) (B : Finset Y) (R : X → Y → Prop)
    [∀ x y, Decidable (R x y)] : Finset (X × Y) :=
  (A.product B).filter (fun p => R p.1 p.2)

theorem bsgEdges_card_rows (A : Finset X) (B : Finset Y) (R : X → Y → Prop)
    [∀ x y, Decidable (R x y)] :
    (bsgEdges A B R).card = ∑ a ∈ A, (B.filter (R a)).card := by
  simp only [bsgEdges, Finset.card_eq_sum_ones, Finset.sum_filter]
  exact Finset.sum_product A B (fun p => if R p.1 p.2 then (1:ℕ) else 0)

theorem bsgEdges_card_cols (A : Finset X) (B : Finset Y) (R : X → Y → Prop)
    [∀ x y, Decidable (R x y)] :
    (bsgEdges A B R).card = ∑ b ∈ B, (A.filter (fun a => R a b)).card := by
  simp only [bsgEdges, Finset.card_eq_sum_ones, Finset.sum_filter]
  exact Finset.sum_product_right A B (fun p => if R p.1 p.2 then (1:ℕ) else 0)

def bsgSecond (A A' : Finset X) (B : Finset Y) (R : X → Y → Prop)
    [∀ x y, Decidable (R x y)] (K : ℝ) : Finset Y := by
  classical
  exact B.filter (fun b => (A.card:ℝ)/(16*K^2) ≤ (A'.filter (fun a => R a b)).card)

theorem bsgSecond_subset (A A' : Finset X) (B : Finset Y) (R : X → Y → Prop)
    [∀ x y, Decidable (R x y)] (K : ℝ) :
    bsgSecond A A' B R K ⊆ B := by
  classical
  exact Finset.filter_subset _ _

theorem bsgSecond_degree (A A' : Finset X) (B : Finset Y) (R : X → Y → Prop)
    [∀ x y, Decidable (R x y)] (K : ℝ) {b : Y}
    (hb : b ∈ bsgSecond A A' B R K) :
    (A.card:ℝ)/(16*K^2) ≤ (A'.filter (fun a => R a b)).card := by
  classical
  exact (Finset.mem_filter.mp hb).2

theorem bsgSecond_edges (A A' : Finset X) (B : Finset Y) (R : X → Y → Prop)
    [∀ x y, Decidable (R x y)] {K : ℝ} (hK : 0 < K)
    (hA : (A.card:ℝ)/(4*K) ≤ A'.card)
    (hrow : ∀ a ∈ A', (B.card:ℝ)/(2*K) ≤ (B.filter (R a)).card) :
    (A.card:ℝ)*B.card/(16*K^2) ≤ (bsgEdges A' (bsgSecond A A' B R K) R).card := by
  classical
  let B' := bsgSecond A A' B R K
  have h1 : (A.card:ℝ)*B.card/(8*K^2) ≤ (bsgEdges A' B R).card := by
    rw [bsgEdges_card_rows, Nat.cast_sum]
    calc
      _ = ((A.card:ℝ)/(4*K))*((B.card:ℝ)/(2*K)) := by field_simp [ne_of_gt hK] <;> ring_nf <;> simp
      _ ≤ (A'.card:ℝ)*((B.card:ℝ)/(2*K)) := mul_le_mul_of_nonneg_right hA (by positivity)
      _ = ∑ a ∈ A', (B.card:ℝ)/(2*K) := by simp [mul_comm]
      _ ≤ _ := Finset.sum_le_sum hrow
  have h2 : (bsgEdges A' (B \ B') R).card ≤ (A.card:ℝ)*B.card/(16*K^2) := by
    rw [bsgEdges_card_cols, Nat.cast_sum]
    calc
      _ ≤ ∑ b ∈ B \ B', (A.card:ℝ)/(16*K^2) := by
        apply Finset.sum_le_sum
        intro b hb
        have hh := Finset.mem_sdiff.mp hb
        exact le_of_lt (lt_of_not_ge (fun h => hh.2 (Finset.mem_filter.mpr ⟨hh.1,h⟩)))
      _ = ((B \ B').card:ℝ)*((A.card:ℝ)/(16*K^2)) := by simp [mul_comm]
      _ ≤ (B.card:ℝ)*((A.card:ℝ)/(16*K^2)) := mul_le_mul_of_nonneg_right
        (by exact_mod_cast Finset.card_le_card (Finset.sdiff_subset (s:=B) (t:=B'))) (by positivity)
      _ = _ := by ring
  have hsplit : (bsgEdges A' B R).card =
      (bsgEdges A' B' R).card + (bsgEdges A' (B \ B') R).card := by
    simp only [bsgEdges_card_cols]
    have hsub : B' ⊆ B := bsgSecond_subset A A' B R K
    rw [← Finset.sum_sdiff hsub]
    omega
  have hsplit' : ((bsgEdges A' B R).card:ℝ) =
      (bsgEdges A' B' R).card + (bsgEdges A' (B \ B') R).card := by exact_mod_cast hsplit
  change _ ≤ ((bsgEdges A' B' R).card : ℝ)
  have hh : (A.card:ℝ)*B.card/(8*K^2) = 2*((A.card:ℝ)*B.card/(16*K^2)) := by ring
  linarith

/-- Walks, not paths: repeated vertices are allowed. -/
def bsgWalks (A' : Finset X) (B : Finset Y) (R : X → Y → Prop)
    [∀ x y, Decidable (R x y)] (a : X) (b : Y) : Finset (X × Y) :=
  (A'.product B).filter (fun p => R a p.2 ∧ R p.1 p.2 ∧ R p.1 b)

theorem bsgWalks_lower (A A' : Finset X) (B : Finset Y) (R : X → Y → Prop)
    [∀ x y, Decidable (R x y)] {K : ℝ} (hK : 0 < K)
    (hbad : ∀ a ∈ A', ((A'.filter (fun a' =>
      ((B.filter (fun b => R a b ∧ R a' b)).card:ℝ) < (B.card:ℝ)/(128*K^3))).card:ℝ)
      < (A.card:ℝ)/(32*K^2))
    (a : X) (ha : a ∈ A') (b : Y) (hb : b ∈ bsgSecond A A' B R K) :
    (A.card:ℝ)*B.card/(4096*K^5) ≤ (bsgWalks A' B R a b).card := by
  classical
  let S := A'.filter (fun a' => R a' b)
  let Bad := A'.filter (fun a' =>
    ((B.filter (fun b => R a b ∧ R a' b)).card:ℝ) < (B.card:ℝ)/(128*K^3))
  let G := S \ Bad
  have hS : (A.card:ℝ)/(16*K^2) ≤ S.card := bsgSecond_degree A A' B R K hb
  have hBad : (Bad.card:ℝ) < (A.card:ℝ)/(32*K^2) := hbad a ha
  have hG : (A.card:ℝ)/(32*K^2) ≤ G.card := by
    have h := Finset.card_le_card (show S ⊆ G ∪ Bad from by
      intro x hx; by_cases h : x ∈ Bad
      · exact Finset.mem_union_right _ h
      · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hx,h⟩))
    have hh : (S.card:ℝ) ≤ (G.card:ℝ)+Bad.card := by
      exact_mod_cast h.trans (Finset.card_union_le _ _)
    have heq : (A.card:ℝ)/(16*K^2) = 2*((A.card:ℝ)/(32*K^2)) := by ring
    linarith
  have hGood : ∀ a' ∈ G, (B.card:ℝ)/(128*K^3) ≤
      (B.filter (fun b' => R a b' ∧ R a' b')).card := by
    intro a' ha'
    obtain ⟨hs,hn⟩ := Finset.mem_sdiff.mp ha'
    exact le_of_not_gt (fun h => hn (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hs).1,h⟩))
  have hWalk : (bsgWalks A' B R a b).card =
      ∑ a' ∈ A', (B.filter (fun b' => R a b' ∧ R a' b' ∧ R a' b)).card := by
    exact bsgEdges_card_rows A' B (fun a' b' => R a b' ∧ R a' b' ∧ R a' b)
  rw [hWalk,Nat.cast_sum]
  calc
    _ = ((A.card:ℝ)/(32*K^2))*((B.card:ℝ)/(128*K^3)) := by field_simp [ne_of_gt hK] <;> ring_nf <;> simp
    _ ≤ (G.card:ℝ)*((B.card:ℝ)/(128*K^3)) := mul_le_mul_of_nonneg_right hG (by positivity)
    _ = ∑ a' ∈ G, (B.card:ℝ)/(128*K^3) := by simp [mul_comm]
    _ ≤ ∑ a' ∈ G, ((B.filter (fun b' => R a b' ∧ R a' b' ∧ R a' b)).card:ℝ) := by
      apply Finset.sum_le_sum
      intro a' ha'
      have hr := (Finset.mem_filter.mp (Finset.mem_sdiff.mp ha').1).2
      simpa only [hr, and_true] using hGood a' ha'
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg
      (fun x hx => (Finset.mem_filter.mp (Finset.mem_sdiff.mp hx).1).1)
      (fun _ _ _ => Nat.cast_nonneg _)

end
end Falconer
