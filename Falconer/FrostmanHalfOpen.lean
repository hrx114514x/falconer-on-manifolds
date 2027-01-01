import Mathlib.Topology.MetricSpace.Pseudo.Pi
import Mathlib.Data.Real.Basic
import Mathlib.Tactic

/-! Half-open coordinate cubes for the spatial Frostman subdivision. -/

namespace Falconer

structure FrostmanCube (d : ℕ) where
  origin : Fin d → ℝ
  side : ℝ
  pos : 0 < side

namespace FrostmanCube

variable {d : ℕ}

def carrier (C : FrostmanCube d) : Set (Fin d → ℝ) :=
  {x | ∀ i, C.origin i ≤ x i ∧ x i < C.origin i + C.side}

noncomputable def child (C : FrostmanCube d) (b : Fin d → Bool) : FrostmanCube d :=
  ⟨fun i ↦ C.origin i + if b i then C.side / 2 else 0, C.side / 2, div_pos C.pos (by norm_num)⟩

theorem origin_mem (C : FrostmanCube d) : C.origin ∈ C.carrier :=
  fun _ ↦ ⟨le_rfl, lt_add_of_pos_right _ C.pos⟩

theorem child_subset (C : FrostmanCube d) (b : Fin d → Bool) :
    (C.child b).carrier ⊆ C.carrier := by
  intro x hx i
  have h := hx i
  change C.origin i + (if b i then C.side / 2 else 0) ≤ x i ∧
    x i < C.origin i + (if b i then C.side / 2 else 0) + C.side / 2 at h
  have hp := C.pos
  cases hb : b i <;> simp [hb] at h <;> constructor <;> linarith [h.1,h.2]

theorem exists_child (C : FrostmanCube d) {x : Fin d → ℝ}
    (hx : x ∈ C.carrier) : ∃ b, x ∈ (C.child b).carrier := by
  classical
  refine ⟨fun i ↦ decide (C.origin i + C.side / 2 ≤ x i), ?_⟩
  intro i
  change C.origin i + (if decide (C.origin i + C.side / 2 ≤ x i) then C.side / 2 else 0)
    ≤ x i ∧ x i < C.origin i +
      (if decide (C.origin i + C.side / 2 ≤ x i) then C.side / 2 else 0) + C.side / 2
  have h := hx i
  by_cases hi : C.origin i + C.side / 2 ≤ x i
  · simp [hi]; linarith [h.2]
  · simp [hi]; exact ⟨by linarith [h.1], lt_of_not_ge hi⟩

theorem child_eq_of_mem (C : FrostmanCube d) {b c : Fin d → Bool}
    {x : Fin d → ℝ} (hb : x ∈ (C.child b).carrier)
    (hc : x ∈ (C.child c).carrier) : b = c := by
  funext i
  have h := hb i
  have k := hc i
  change C.origin i + (if b i then C.side / 2 else 0) ≤ x i ∧
    x i < C.origin i + (if b i then C.side / 2 else 0) + C.side / 2 at h
  change C.origin i + (if c i then C.side / 2 else 0) ≤ x i ∧
    x i < C.origin i + (if c i then C.side / 2 else 0) + C.side / 2 at k
  cases hbi : b i <;> cases hci : c i <;> simp [hbi,hci] at h k ⊢ <;>
    linarith [h.1,h.2,k.1,k.2]

noncomputable def descend (C : FrostmanCube d) : List (Fin d → Bool) → FrostmanCube d
  | [] => C
  | b :: p => (C.child b).descend p

theorem descend_subset (C : FrostmanCube d) (p : List (Fin d → Bool)) :
    (C.descend p).carrier ⊆ C.carrier := by
  induction p generalizing C with
  | nil => exact Set.Subset.rfl
  | cons b p ih => exact (ih (C.child b)).trans (C.child_subset b)

theorem exists_descend (C : FrostmanCube d) {x : Fin d → ℝ}
    (hx : x ∈ C.carrier) (n : ℕ) :
    ∃ p : List (Fin d → Bool), p.length = n ∧ x ∈ (C.descend p).carrier := by
  induction n generalizing C with
  | zero => exact ⟨[],rfl,hx⟩
  | succ n ih =>
    obtain ⟨b,hb⟩ := C.exists_child hx
    obtain ⟨p,hp,hmem⟩ := ih (C.child b) hb
    exact ⟨b::p, by simp [hp],hmem⟩

theorem descend_eq_of_mem (C : FrostmanCube d) (p q : List (Fin d → Bool))
    (hlen : p.length = q.length) {x : Fin d → ℝ}
    (hp : x ∈ (C.descend p).carrier) (hq : x ∈ (C.descend q).carrier) : p = q := by
  induction p generalizing C q with
  | nil => simpa using hlen.symm
  | cons b p ih =>
    cases q with
    | nil => simp at hlen
    | cons c q =>
      have he := C.child_eq_of_mem ((C.child b).descend_subset p hp)
        ((C.child c).descend_subset q hq)
      subst c
      rw [ih (C.child b) q (by simpa using hlen) hp hq]

theorem descend_side (C : FrostmanCube d) (p : List (Fin d → Bool)) :
    (C.descend p).side = C.side / 2 ^ p.length := by
  induction p generalizing C with
  | nil => simp [descend]
  | cons b p ih =>
    rw [descend, ih]
    simp [child, pow_succ, div_div, mul_comm]

def code : List (Fin d → Bool) → Fin d → ℤ
  | [], _ => 0
  | b :: p, i => (if b i then 2 ^ p.length else 0) + code p i

theorem descend_origin (C : FrostmanCube d) (p : List (Fin d → Bool)) (i : Fin d) :
    (C.descend p).origin i = C.origin i + (C.descend p).side * (code p i : ℝ) := by
  induction p generalizing C with
  | nil => simp [descend, code]
  | cons b p ih =>
    rw [descend, ih, descend_side]
    simp only [child, code, Int.cast_add]
    have hn : (2:ℝ)^p.length ≠ 0 := by positivity
    cases hbi : b i <;> (simp [hbi] <;> field_simp <;> ring)

theorem code_inj_at_depth (C : FrostmanCube d) (p q : List (Fin d → Bool))
    (h : p.length = q.length) (hc : code p = code q) : p = q := by
  have hs : (C.descend p).side = (C.descend q).side := by rw [descend_side,descend_side,h]
  apply C.descend_eq_of_mem p q h (C.descend p).origin_mem
  intro i
  have ho : (C.descend p).origin i = (C.descend q).origin i := by
    rw [descend_origin,descend_origin,hs,hc]
  rw [ho]
  exact ⟨le_rfl, lt_add_of_pos_right _ (C.descend q).pos⟩

theorem code_distance_le_three (C : FrostmanCube d) (p q : List (Fin d → Bool))
    (h : p.length = q.length) {u v : Fin d → ℝ}
    (hu : u ∈ (C.descend p).carrier) (hv : v ∈ (C.descend q).carrier)
    (i : Fin d) (hd : |u i - v i| ≤ 2 * (C.descend p).side) :
    |code p i - code q i| ≤ 3 := by
  have hs : (C.descend q).side = (C.descend p).side := by rw [descend_side,descend_side,h]
  have hu := hu i
  have hv := hv i
  rw [C.descend_origin p i] at hu
  rw [C.descend_origin q i, hs] at hv
  obtain ⟨hl,hr⟩ := abs_le.mp hd
  have hpos := (C.descend p).pos
  have hp : (code p i : ℝ) - (code q i : ℝ) ≤ 3 := by
    apply le_of_not_gt
    intro hh
    have ht := mul_lt_mul_of_pos_left hh hpos
    linarith [hu.1,hu.2,hv.1,hv.2]
  have hq : -(3:ℝ) ≤ (code p i : ℝ) - (code q i : ℝ) := by
    apply le_of_not_gt
    intro hh
    have ht := mul_lt_mul_of_pos_left hh hpos
    linarith [hu.1,hu.2,hv.1,hv.2]
  rw [abs_le]
  exact ⟨by exact_mod_cast hq, by exact_mod_cast hp⟩

/-- At most seven grid origins per coordinate fit a family of mutually
nearby hit witnesses at one level. -/
theorem card_hit_le (C : FrostmanCube d) (P : Finset (List (Fin d → Bool)))
    (n : ℕ) (hdepth : ∀ p ∈ P, List.length p = n)
    (x : P → Fin d → ℝ) (hx : ∀ p : P, x p ∈ (C.descend p.val).carrier)
    (hd : ∀ p q : P, ∀ i, |x p i - x q i| ≤ 2 * (C.descend p.val).side) :
    P.card ≤ 7 ^ d := by
  classical
  by_cases he : P.Nonempty
  · obtain ⟨a,ha⟩ := he
    let a' : P := ⟨a,ha⟩
    have hbox (p : P) (i : Fin d) : |code p.val i - code a i| ≤ 3 :=
      C.code_distance_le_three p.val a
        ((hdepth _ p.property).trans (hdepth _ ha).symm)
        (hx p) (hx a') i (hd p a' i)
    let f (p : P) (i : Fin d) : Fin 7 :=
      ⟨(code p.val i - code a i + 3).toNat, by
        have h := (abs_le.mp (hbox p i)).2
        omega⟩
    have hf : Function.Injective f := by
      intro p q hpq
      apply Subtype.ext
      apply C.code_inj_at_depth p.val q.val ((hdepth _ p.property).trans (hdepth _ q.property).symm)
      funext i
      have hv := congrArg (fun (g : Fin d → Fin 7) ↦ (g i).val) hpq
      change (code p.val i - code a i + 3).toNat =
        (code q.val i - code a i + 3).toNat at hv
      have hp := (abs_le.mp (hbox p i)).1
      have hq := (abs_le.mp (hbox q i)).1
      omega
    simpa using Fintype.card_le_of_injective f hf
  · simp [Finset.not_nonempty_iff_eq_empty.mp he]

theorem dist_le_side (C : FrostmanCube d) {u v : Fin d → ℝ}
    (hu : u ∈ C.carrier) (hv : v ∈ C.carrier) : dist u v ≤ C.side := by
  apply (dist_pi_le_iff C.pos.le).2
  intro i
  rw [Real.dist_eq, abs_le]
  constructor <;> linarith [(hu i).1,(hu i).2,(hv i).1,(hv i).2]

theorem card_ball_hit_le (C : FrostmanCube d) (P : Finset (List (Fin d → Bool)))
    (n : ℕ) (hdepth : ∀ p ∈ P, List.length p = n)
    {z : Fin d → ℝ} {r : ℝ} (hr : r ≤ C.side / 2 ^ n)
    (hHit : ∀ p ∈ P, ((C.descend p).carrier ∩ Metric.ball z r).Nonempty) :
    P.card ≤ 7 ^ d := by
  classical
  have hex (p : P) : ∃ x, x ∈ (C.descend p.val).carrier ∩ Metric.ball z r := hHit p.val p.property
  choose x hx using hex
  apply C.card_hit_le P n hdepth x (fun p ↦ (hx p).1)
  intro p q i
  rw [← Real.dist_eq, descend_side, hdepth p.val p.property]
  apply (dist_le_pi_dist _ _ i).trans
  have h1 := Metric.mem_ball.mp (hx p).2
  have h2 := Metric.mem_ball.mp (hx q).2
  have ht := dist_triangle_right (x p) (x q) z
  linarith

end FrostmanCube

end Falconer
