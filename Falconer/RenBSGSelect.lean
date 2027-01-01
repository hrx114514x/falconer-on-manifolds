import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

/-! A deterministic ordered-pair counting proof of the selected-column
step in the edge-preserving finite BSG lemma. -/
namespace Falconer
open scoped BigOperators
noncomputable section
variable {α β : Type*} [DecidableEq α] [DecidableEq β]

private theorem renBSG_card_filter_sum {γ : Type*} (S : Finset γ) (p : γ → Prop)
    [DecidablePred p] :
    ((S.filter p).card : ℝ) = ∑ x ∈ S, if p x then (1:ℝ) else 0 := by
  rw [← Finset.sum_filter]
  simp

private theorem renBSG_degree_swap (A : Finset α) (B : Finset β)
    (R : α → β → Prop) [DecidableRel R] :
    (∑ a ∈ A, ((B.filter (R a)).card : ℝ)) =
      ∑ b ∈ B, ((A.filter (fun a => R a b)).card : ℝ) := by
  simp_rw [renBSG_card_filter_sum]
  exact Finset.sum_comm

/-- The actual selected set consists of high-degree original rows and
has few ordered bad partners for every row, at the advertised constants. -/
theorem renBSG_select (A : Finset α) (B : Finset β) (R : α → β → Prop)
    [DecidableRel R] {K : ℝ} (hK : 1 ≤ K)
    (hA : A.Nonempty) (hB : B.Nonempty)
    (hedge : (A.card:ℝ)*(B.card:ℝ)/K ≤ ∑ a ∈ A, ((B.filter (R a)).card:ℝ)) :
    ∃ A' ⊆ A, (A.card:ℝ)/(4*K) ≤ A'.card ∧
      (∀ a ∈ A', (B.card:ℝ)/(2*K) ≤ (B.filter (R a)).card) ∧
      (∀ a ∈ A', ((A'.filter (fun a' => ((B.filter fun b => R a b ∧ R a' b).card:ℝ) <
        (B.card:ℝ)/(128*K^3))).card:ℝ) < (A.card:ℝ)/(32*K^2)) := by
  classical
  let m : ℝ := A.card
  let n : ℝ := B.card
  have hm : 0 < m := by dsimp [m]; exact_mod_cast hA.card_pos
  have hn : 0 < n := by dsimp [n]; exact_mod_cast hB.card_pos
  have hk : 0 < K := by linarith
  let deg := fun a : α => ((B.filter (R a)).card : ℝ)
  let A₀ := A.filter fun a => n/(2*K) ≤ deg a
  have hA₀ : A₀ ⊆ A := Finset.filter_subset _ _
  have hlo : m*n/(2*K) ≤ ∑ a ∈ A₀, deg a := by
    have hs : (∑ a ∈ A, deg a) ≤ (∑ a ∈ A₀, deg a) + m*(n/(2*K)) := by
      rw [← Finset.sum_sdiff hA₀]
      have hh : (∑ a ∈ A \ A₀, deg a) ≤ m*(n/(2*K)) := by
        calc
          _ ≤ ∑ _a ∈ A \ A₀, n/(2*K) := by
            apply Finset.sum_le_sum
            intro a ha
            have ha' := Finset.mem_sdiff.mp ha
            exact le_of_lt (lt_of_not_ge (fun h => ha'.2 (Finset.mem_filter.mpr ⟨ha'.1,h⟩)))
          _ = ((A \ A₀).card:ℝ)*(n/(2*K)) := by simp
          _ ≤ _ := mul_le_mul_of_nonneg_right (by dsimp [m]; exact_mod_cast Finset.card_le_card (Finset.sdiff_subset : A \ A₀ ⊆ A)) (by positivity)
      linarith
    change m*n/K ≤ ∑ a ∈ A, deg a at hedge
    have he : m*n/K = 2*(m*n/(2*K)) := by field_simp [hk.ne'] <;> ring
    have he' : m*(n/(2*K)) = m*n/(2*K) := by ring
    linarith
  let N := fun b : β => A₀.filter fun a => R a b
  let bad := fun a a' : α => ((B.filter fun b => R a b ∧ R a' b).card:ℝ) < n/(128*K^3)
  let cost := fun b a => (((N b).filter (bad a)).card:ℝ)
  let C := fun b : β => (N b).filter fun a => cost b a < m/(32*K^2)
  let D := fun b : β => (N b).filter fun a => m/(32*K^2) ≤ cost b a
  have htotal : (∑ b ∈ B, ∑ a ∈ N b, cost b a) ≤ m^2*n/(128*K^3) := by
    have he : (∑ b ∈ B, ∑ a ∈ N b, cost b a) =
        ∑ a ∈ A₀, ∑ a' ∈ A₀, if bad a a' then ((B.filter fun b => R a b ∧ R a' b).card:ℝ) else 0 := by
      calc
        _ = ∑ b ∈ B, ∑ a ∈ A₀, ∑ a' ∈ A₀,
              if R a b ∧ R a' b ∧ bad a a' then (1:ℝ) else 0 := by
          apply Finset.sum_congr rfl
          intro b hb
          simp only [N, Finset.sum_filter]
          apply Finset.sum_congr rfl
          intro a ha
          by_cases hra : R a b
          · simp only [hra,if_true,true_and,cost,N,renBSG_card_filter_sum,Finset.sum_filter]
            apply Finset.sum_congr rfl
            intro a' ha'
            split_ifs <;> simp_all
          · simp [hra]
        _ = ∑ a ∈ A₀, ∑ a' ∈ A₀, ∑ b ∈ B,
              if R a b ∧ R a' b ∧ bad a a' then (1:ℝ) else 0 := by
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro a ha
          rw [Finset.sum_comm]
        _ = _ := by
          apply Finset.sum_congr rfl
          intro a ha
          apply Finset.sum_congr rfl
          intro a' ha'
          by_cases hb : bad a a'
          · simp only [hb,and_true,if_true]
            rw [renBSG_card_filter_sum]
          · simp [hb]
    rw [he]
    have hcard : (A₀.card:ℝ) ≤ m := by dsimp [m]; exact_mod_cast Finset.card_le_card hA₀
    calc
      _ ≤ ∑ a ∈ A₀, ∑ _a' ∈ A₀, n/(128*K^3) := by
        apply Finset.sum_le_sum; intro a ha
        apply Finset.sum_le_sum; intro a' ha'
        split_ifs with h
        · exact h.le
        · positivity
      _ = (A₀.card:ℝ)*(A₀.card:ℝ)*(n/(128*K^3)) := by simp; ring
      _ ≤ m*m*(n/(128*K^3)) := by gcongr
      _ = _ := by ring
  have hcharge : (∑ b ∈ B, (D b).card : ℝ)* (m/(32*K^2)) ≤ m^2*n/(128*K^3) := by
    rw [Finset.sum_mul]
    apply le_trans _ htotal
    apply Finset.sum_le_sum
    intro b hb
    calc
      _ = ∑ _a ∈ D b, m/(32*K^2) := by simp
      _ ≤ ∑ a ∈ D b, cost b a := Finset.sum_le_sum fun a ha => (Finset.mem_filter.mp ha).2
      _ ≤ ∑ a ∈ N b, cost b a :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun a _ _ => by positivity)
  have hremoved : (∑ b ∈ B, (D b).card : ℝ) ≤ m*n/(4*K) := by
    have hcharge' := (le_div_iff₀ (show 0 < m/(32*K^2) by positivity)).mpr hcharge
    calc
      _ ≤ m^2*n/(128*K^3)/(m/(32*K^2)) := hcharge'
      _ = _ := by field_simp [hk.ne', hm.ne'] <;> ring
  have hcount : ∀ b, ((N b).card:ℝ) = (C b).card + (D b).card := by
    intro b
    have h₁ : Disjoint (C b) (D b) := Finset.disjoint_left.mpr fun a hc hd =>
      (not_le_of_gt (Finset.mem_filter.mp hc).2) (Finset.mem_filter.mp hd).2
    have h₂ : C b ∪ D b = N b := by
      ext a; simp only [Finset.mem_union,C,D,Finset.mem_filter]
      exact ⟨fun h => h.elim And.left And.left,fun h => (lt_or_ge (cost b a) (m/(32*K^2))).imp (And.intro h) (And.intro h)⟩
    have hh := Finset.card_union_of_disjoint h₁
    rw [h₂] at hh
    exact_mod_cast hh
  have hsum : m*n/(4*K) ≤ ∑ b ∈ B, ((C b).card:ℝ) := by
    have hh : (∑ b ∈ B, ((N b).card:ℝ)) = ∑ a ∈ A₀, deg a :=
      (renBSG_degree_swap A₀ B R).symm
    simp_rw [hcount] at hh
    rw [Finset.sum_add_distrib] at hh
    have hh' : m*n/(2*K) = 2*(m*n/(4*K)) := by field_simp [hk.ne'] <;> ring
    linarith
  have hx : ∃ b ∈ B, m/(4*K) ≤ ((C b).card:ℝ) := by
    by_contra hnot
    push_neg at hnot
    have h := Finset.sum_lt_sum_of_nonempty hB hnot
    have he : (∑ _b ∈ B, m/(4*K)) = m*n/(4*K) := by simp [n]; ring
    rw [he] at h
    linarith
  obtain ⟨b,hb,hc⟩ := hx
  refine ⟨C b,(Finset.filter_subset _ _).trans ((Finset.filter_subset _ _).trans hA₀),hc,?_,?_⟩
  · intro a ha
    exact (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp ha).1).1).2
  · intro a ha
    change ((C b).filter (bad a)).card < (m/(32*K^2))
    have hcc : (((C b).filter (bad a)).card : ℝ) ≤ cost b a := by
      dsimp [cost]
      exact_mod_cast Finset.card_le_card (Finset.filter_subset_filter _ (Finset.filter_subset _ _))
    exact hcc.trans_lt (Finset.mem_filter.mp ha).2
end
end Falconer
