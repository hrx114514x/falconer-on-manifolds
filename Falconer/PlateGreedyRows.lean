import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Tactic

/-! Finite row operations for coarse plate removal. A certificate is
one actual representative plane whose incidence pattern is supplied as a
finite set of opposite cells. Each event records the cells deleted by
that certificate. The mass of a whole-cell deletion is used, rather
than merely the mass of its intersection with the geometric plate. -/
namespace Falconer
open scoped BigOperators
noncomputable section
variable {C P : Type*} [DecidableEq C]

def plateRowMass (w : C → ℝ) (S : Finset C) : ℝ := ∑ c ∈ S, w c

theorem plateRowMass_nonneg (w : C → ℝ) (hw : ∀ c, 0 ≤ w c) (S : Finset C) :
    0 ≤ plateRowMass w S := Finset.sum_nonneg fun c _ => hw c

theorem plateRowMass_mono (w : C → ℝ) (hw : ∀ c, 0 ≤ w c)
    {S T : Finset C} (h : S ⊆ T) : plateRowMass w S ≤ plateRowMass w T :=
  Finset.sum_le_sum_of_subset_of_nonneg h fun c _ _ => hw c

theorem plateRowMass_delete (w : C → ℝ) (S T : Finset C) :
    plateRowMass w (S \ T) + plateRowMass w (S ∩ T) = plateRowMass w S := by
  rw [plateRowMass,plateRowMass,plateRowMass,← Finset.sum_union]
  · congr 1
    ext x
    simp
    tauto
  · exact Finset.disjoint_left.mpr (by intro x hx hy; exact (Finset.mem_sdiff.mp hx).2 (Finset.mem_inter.mp hy).2)

/-- The event's cell-set is the actual intersection with the current row.
The certificate is retained, so no measurable choice of a plane on a
continuum of pins is required. -/
inductive PlateRowTrace (w : C → ℝ) (pattern : P → Finset C) (τ : ℝ) :
    Finset C → List (P × Finset C) → Finset C → Prop
  | nil (S : Finset C) : PlateRowTrace w pattern τ S [] S
  | cons {S U : Finset C} {p : P} {ev : List (P × Finset C)}
      (h : τ < plateRowMass w (S ∩ pattern p))
      (tail : PlateRowTrace w pattern τ (S \ pattern p) ev U) :
      PlateRowTrace w pattern τ S ((p, S ∩ pattern p) :: ev) U

variable {w : C → ℝ} {pattern : P → Finset C} {τ : ℝ}

theorem PlateRowTrace.final_subset {S U : Finset C} {ev : List (P × Finset C)}
    (h : PlateRowTrace w pattern τ S ev U) : U ⊆ S := by
  induction h with
  | nil => exact Finset.Subset.rfl
  | cons h tail ih => exact ih.trans Finset.sdiff_subset

theorem PlateRowTrace.event_subset {S U : Finset C} {ev : List (P × Finset C)}
    (h : PlateRowTrace w pattern τ S ev U) :
    ∀ e ∈ ev, e.2 ⊆ S ∧ e.2 ⊆ pattern e.1 := by
  induction h with
  | nil => simp
  | @cons S U p ev ht tail ih =>
    intro e he
    rcases List.mem_cons.mp he with rfl | he
    · exact ⟨Finset.inter_subset_left,Finset.inter_subset_right⟩
    · exact ⟨(ih e he).1.trans Finset.sdiff_subset,(ih e he).2⟩

theorem PlateRowTrace.event_disjoint_final {S U : Finset C} {ev : List (P × Finset C)}
    (h : PlateRowTrace w pattern τ S ev U) : ∀ e ∈ ev, Disjoint e.2 U := by
  induction h with
  | nil => simp
  | @cons S U p ev ht tail ih =>
    intro e he
    rcases List.mem_cons.mp he with rfl | he
    · apply Finset.disjoint_left.mpr
      intro c hc hcu
      exact (Finset.mem_sdiff.mp (tail.final_subset hcu)).2 (Finset.mem_inter.mp hc).2
    · exact ih e he

theorem PlateRowTrace.pairwise_disjoint {S U : Finset C} {ev : List (P × Finset C)}
    (h : PlateRowTrace w pattern τ S ev U) :
    ev.Pairwise (fun a b => Disjoint a.2 b.2) := by
  induction h with
  | nil => exact List.Pairwise.nil
  | @cons S U p ev ht tail ih =>
    apply List.Pairwise.cons _ ih
    intro e he
    apply Finset.disjoint_left.mpr
    intro c hc hec
    exact (Finset.mem_sdiff.mp ((tail.event_subset e he).1 hec)).2 (Finset.mem_inter.mp hc).2

/-- Every initial cell is either surviving or recorded by exactly one
event (uniqueness follows from pairwise disjointness). -/
theorem PlateRowTrace.membership_partition {S U : Finset C} {ev : List (P × Finset C)}
    (h : PlateRowTrace w pattern τ S ev U) (c : C) :
    c ∈ S ↔ c ∈ U ∨ ∃ e ∈ ev, c ∈ e.2 := by
  induction h with
  | nil => simp
  | @cons S U p ev ht tail ih =>
    simp only [List.mem_cons]
    constructor
    · intro hc
      by_cases hp : c ∈ pattern p
      · exact Or.inr ⟨_,Or.inl rfl,Finset.mem_inter.mpr ⟨hc,hp⟩⟩
      · rcases ih.mp (Finset.mem_sdiff.mpr ⟨hc,hp⟩) with hU | ⟨e,he,hce⟩
        · exact Or.inl hU
        · exact Or.inr ⟨e,Or.inr he,hce⟩
    · rintro (hU | ⟨e,he,hce⟩)
      · exact (Finset.mem_sdiff.mp (ih.mpr (Or.inl hU))).1
      · rcases he with rfl | he
        · exact (Finset.mem_inter.mp hce).1
        · exact (Finset.mem_sdiff.mp (ih.mpr (Or.inr ⟨e,he,hce⟩))).1

/-- Exact accounting of all removed mass. -/
theorem PlateRowTrace.mass_partition {S U : Finset C} {ev : List (P × Finset C)}
    (h : PlateRowTrace w pattern τ S ev U) :
    plateRowMass w U + (ev.map fun e => plateRowMass w e.2).sum = plateRowMass w S := by
  induction h with
  | nil => simp
  | @cons S U p ev ht tail ih =>
    simp only [List.map_cons,List.sum_cons]
    linarith [plateRowMass_delete w S (pattern p)]

theorem PlateRowTrace.event_heavy {S U : Finset C} {ev : List (P × Finset C)}
    (h : PlateRowTrace w pattern τ S ev U) :
    ∀ e ∈ ev, τ < plateRowMass w e.2 := by
  induction h with
  | nil => simp
  | @cons S U p ev ht tail ih =>
    intro e he
    rcases List.mem_cons.mp he with rfl | he
    · exact ht
    · exact ih e he

/-- All possible plate patterns on the given row are literally a finite
family of subsets. Choosing one actual certificate for each realized
pattern does not require a global finite net of planes. -/
theorem plate_finite_patterns (S : Finset C) (pattern : P → Finset C) :
    ∃ T : Finset (Finset C), T.card ≤ 2^S.card ∧
      (∀ p, S ∩ pattern p ∈ T) ∧
      (∀ t ∈ T, ∃ p, S ∩ pattern p = t) := by
  classical
  let T := S.powerset.filter fun t => ∃ p, S ∩ pattern p = t
  refine ⟨T,?_,?_,?_⟩
  · simpa only [Finset.card_powerset] using (Finset.card_filter_le S.powerset (fun t => ∃ p, S ∩ pattern p = t))
  · intro p
    exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr Finset.inter_subset_left,p,rfl⟩
  · intro t ht
    exact (Finset.mem_filter.mp ht).2

/-- A selected certificate can never be selected again, since the first
event exhausts every surviving incident cell. -/
theorem PlateRowTrace.certificates_nodup {S U : Finset C}
    {ev : List (P × Finset C)} (h : PlateRowTrace w pattern τ S ev U)
    (hτ : 0 ≤ τ) : (ev.map Prod.fst).Nodup := by
  induction h with
  | nil => exact List.nodup_nil
  | @cons S U p ev ht tail ih =>
    simp only [List.map_cons,List.nodup_cons]
    refine ⟨?_,ih⟩
    intro hm
    obtain ⟨e,he,hp⟩ := List.mem_map.mp hm
    have hs := tail.event_subset e he
    have he0 : e.2 = ∅ := by
      apply Finset.eq_empty_iff_forall_not_mem.mpr
      intro c hc
      exact (Finset.mem_sdiff.mp (hs.1 hc)).2 (hp ▸ hs.2 hc)
    have hv := tail.event_heavy e he
    rw [he0,plateRowMass,Finset.sum_empty] at hv
    exact (not_lt_of_ge hτ) hv

/-- Termination on the actual finite set of cells, irrespective of the
cardinality of the certificate type. No compactness or net of all
planes is invoked. -/
theorem plate_greedy_exists (w : C → ℝ) (pattern : P → Finset C) (τ : ℝ) (hτ : 0 ≤ τ)
    (S : Finset C) :
    ∃ ev U, PlateRowTrace w pattern τ S ev U ∧
      ∀ p, plateRowMass w (U ∩ pattern p) ≤ τ := by
  classical
  induction hs : S.card using Nat.strong_induction_on generalizing S with
  | h n ih =>
    by_cases hall : ∀ p, plateRowMass w (S ∩ pattern p) ≤ τ
    · exact ⟨[],S,PlateRowTrace.nil S,hall⟩
    · push_neg at hall
      obtain ⟨p,hp⟩ := hall
      have hne : (S ∩ pattern p).Nonempty := by
        by_contra hn
        rw [Finset.not_nonempty_iff_eq_empty.mp hn,plateRowMass,Finset.sum_empty] at hp
        linarith
      obtain ⟨c,hc⟩ := hne
      have hlt : (S \ pattern p).card < n := by
        rw [← hs]
        apply Finset.card_lt_card
        exact Finset.ssubset_iff_subset_ne.mpr ⟨Finset.sdiff_subset,by
          intro he
          exact (Finset.mem_sdiff.mp (he.symm ▸ (Finset.mem_inter.mp hc).1)).2 (Finset.mem_inter.mp hc).2⟩
      obtain ⟨ev,U,htrace,hfin⟩ := ih _ hlt _ rfl
      exact ⟨(p,S ∩ pattern p)::ev,U,PlateRowTrace.cons hp htrace,hfin⟩

theorem PlateRowTrace.count_budget {S U : Finset C} {ev : List (P × Finset C)}
    (h : PlateRowTrace w pattern τ S ev U) (hw : ∀ c, 0 ≤ w c) (hτ : 0 < τ)
    (hS : plateRowMass w S ≤ 1) : (ev.length : ℝ) ≤ 1 / τ := by
  have hle : (ev.length : ℝ)*τ ≤ plateRowMass w S := by
    clear hS
    induction h with
    | nil S => simpa using plateRowMass_nonneg w hw S
    | @cons S U p ev ht tail ih =>
      simp only [List.length_cons,Nat.cast_add,Nat.cast_one]
      linarith [plateRowMass_delete w S (pattern p)]
  exact (le_div_iff₀ hτ).mpr (hle.trans hS)

/-- Complete finite row result including the actual disjoint events,
the mass budget, and the surviving pattern bound. -/
theorem plate_greedy_row (w : C → ℝ) (hw : ∀ c, 0 ≤ w c)
    (pattern : P → Finset C) (τ : ℝ) (hτ : 0 < τ)
    (S : Finset C) (hS : plateRowMass w S ≤ 1) :
    ∃ ev U, PlateRowTrace w pattern τ S ev U ∧ U ⊆ S ∧
      ev.Pairwise (fun a b => Disjoint a.2 b.2) ∧
      (ev.length : ℝ) ≤ 1 / τ ∧ ∀ p, plateRowMass w (U ∩ pattern p) ≤ τ := by
  obtain ⟨ev,U,htrace,hbound⟩ := plate_greedy_exists w pattern τ hτ.le S
  exact ⟨ev,U,htrace,htrace.final_subset,htrace.pairwise_disjoint,
    htrace.count_budget hw hτ hS,hbound⟩

/-- Deleting more cells (column step) preserves the already obtained
row bounds. -/
theorem plate_greedy_reverse_preserves (w : C → ℝ) (hw : ∀ c, 0 ≤ w c)
    (pattern : P → Finset C) (τ : ℝ) {U V : Finset C}
    (hUV : V ⊆ U) (hbound : ∀ p, plateRowMass w (U ∩ pattern p) ≤ τ) :
    ∀ p, plateRowMass w (V ∩ pattern p) ≤ τ := by
  intro p
  exact (plateRowMass_mono w hw (Finset.inter_subset_inter hUV Finset.Subset.rfl)).trans (hbound p)

end
end Falconer
