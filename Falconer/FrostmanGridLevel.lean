import Falconer.FrostmanHalfOpen
import Falconer.FrostmanLevel

namespace Falconer

open scoped ENNReal

namespace FrostmanCube

variable {d : ℕ}

theorem descend_append (C : FrostmanCube d) (p q : List (Fin d → Bool)) :
    C.descend (p ++ q) = (C.descend p).descend q := by
  induction p generalizing C with
  | nil => rfl
  | cons b p ih => exact ih (C.child b)

def children (p : List (Fin d → Bool)) : Finset (List (Fin d → Bool)) :=
  Finset.univ.map ⟨fun b ↦ p ++ [b], by
    intro a b h
    simpa using List.append_cancel_left h⟩

theorem mem_children {p q : List (Fin d → Bool)} :
    q ∈ children p ↔ ∃ b, p ++ [b] = q := by
  simp [children]

theorem children_sub (C : FrostmanCube d) {p q : List (Fin d → Bool)}
    (hq : q ∈ children p) : (C.descend q).carrier ⊆ (C.descend p).carrier := by
  obtain ⟨b,rfl⟩ := mem_children.mp hq
  rw [descend_append]
  exact (C.descend p).child_subset b

theorem children_cover (C : FrostmanCube d) (p : List (Fin d → Bool))
    {x : Fin d → ℝ} (hx : x ∈ (C.descend p).carrier) :
    ∃ q ∈ children p, x ∈ (C.descend q).carrier := by
  obtain ⟨b,hb⟩ := (C.descend p).exists_child hx
  refine ⟨p ++ [b], mem_children.mpr ⟨b,rfl⟩, ?_⟩
  rwa [descend_append]

def frontier : ℕ → List (Fin d → Bool) → Finset (List (Fin d → Bool))
  | 0, p => {p}
  | n+1, p => (children p).biUnion (frontier n)

theorem frontier_spec (n : ℕ) {p q : List (Fin d → Bool)} :
    q ∈ frontier n p ↔ ∃ t, t.length = n ∧ q = p ++ t := by
  induction n generalizing p q with
  | zero => simp [frontier]
  | succ n ih =>
    simp only [frontier, Finset.mem_biUnion, mem_children, ih]
    constructor
    · rintro ⟨j,⟨b,rfl⟩,t,ht,rfl⟩
      exact ⟨b::t, by simp [ht], by simp [List.append_assoc]⟩
    · rintro ⟨t,ht,rfl⟩
      cases t with
      | nil => simp at ht
      | cons b t =>
        exact ⟨p ++ [b],⟨b,rfl⟩,t,by simpa using ht,by simp [List.append_assoc]⟩

theorem frostmanLevelCost_eq_frontier (cost : List (Fin d → Bool) → ℝ≥0∞)
    (n : ℕ) (p : List (Fin d → Bool)) :
    frostmanLevelCost children cost n p = ∑ q ∈ frontier n p, cost q := by
  classical
  induction n generalizing p with
  | zero => simp [frostmanLevelCost,frontier]
  | succ n ih =>
    simp only [frostmanLevelCost, ih, frontier]
    rw [Finset.sum_biUnion]
    intro a ha b hb hab
    change Disjoint (frontier n a) (frontier n b)
    rw [Finset.disjoint_left]
    intro q hqa hqb
    obtain ⟨a',rfl⟩ := mem_children.mp ha
    obtain ⟨b',rfl⟩ := mem_children.mp hb
    obtain ⟨ta,_,he⟩ := (frontier_spec n).mp hqa
    obtain ⟨tb,_,hf⟩ := (frontier_spec n).mp hqb
    have hh : p ++ (a' :: ta) = p ++ (b' :: tb) := by
      rw [he] at hf
      simpa [List.append_assoc] using hf
    have hhead := congrArg List.head? (List.append_cancel_left hh)
    simp at hhead
    exact hab (by rw [hhead])

theorem levelCost_ball_le (C : FrostmanCube d)
    (cells : List (Fin d → Bool) → Set (Fin d → ℝ))
    (hsub : ∀ p, cells p ⊆ (C.descend p).carrier)
    (budget : List (Fin d → Bool) → ℝ≥0∞)
    (n : ℕ) (M : ℝ≥0∞) (hbudget : ∀ p, List.length p = n → budget p ≤ M)
    {z : Fin d → ℝ} {r : ℝ} (hr : r ≤ C.side / 2 ^ n) :
    frostmanLevelCost children
      (fun p ↦ by classical exact if ((Metric.ball z r) ∩ cells p).Nonempty then budget p else 0)
      n [] ≤ (7 ^ d : ℕ) * M := by
  classical
  rw [frostmanLevelCost_eq_frontier, ← Finset.sum_filter]
  let P := (frontier n ([] : List (Fin d → Bool))).filter
    (fun p ↦ ((Metric.ball z r) ∩ cells p).Nonempty)
  change ∑ q ∈ P, budget q ≤ (7 ^ d : ℕ) * M
  have hdepth : ∀ p ∈ P, List.length p = n := by
    intro p hp
    obtain ⟨t,ht,he⟩ := (frontier_spec n).mp (Finset.mem_filter.mp hp).1
    simpa [he] using ht
  have hcard := C.card_ball_hit_le P n hdepth hr (by
    intro p hp
    obtain ⟨x,hball,hcell⟩ := (Finset.mem_filter.mp hp).2
    exact ⟨x,hsub p hcell,hball⟩)
  calc
    ∑ q ∈ P, budget q ≤ ∑ _q ∈ P, M :=
      Finset.sum_le_sum fun p hp ↦ hbudget p (hdepth p hp)
    _ = (P.card : ℝ≥0∞) * M := by simp
    _ ≤ (7 ^ d : ℕ) * M := mul_le_mul_right' (by exact_mod_cast hcard) M

theorem exists_dyadic_side (C : FrostmanCube d) {r : ℝ} (hr : 0 < r)
    (hrC : r ≤ C.side) : ∃ n : ℕ, r ≤ C.side / 2 ^ n ∧ C.side / 2 ^ n < 2 * r := by
  classical
  have h := pow_unbounded_of_one_lt (C.side / r) (show (1:ℝ) < 2 by norm_num)
  have hpow := Nat.find_spec h
  have hz : Nat.find h ≠ 0 := by
    intro he
    rw [he, pow_zero] at hpow
    exact (not_lt_of_ge ((le_div_iff₀ hr).mpr (by simpa using hrC))) hpow
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero hz
  have hle : (2:ℝ)^n ≤ C.side / r := by
    exact le_of_not_gt (Nat.find_min h (by omega))
  rw [hn, pow_succ] at hpow
  refine ⟨n, (le_div_iff₀ (by positivity)).mpr ?_, (div_lt_iff₀ (by positivity)).mpr ?_⟩
  · simpa [mul_comm] using (le_div_iff₀ hr).mp hle
  · simpa [mul_assoc, mul_comm, mul_left_comm] using (div_lt_iff₀ hr).mp hpow

end FrostmanCube

end Falconer
