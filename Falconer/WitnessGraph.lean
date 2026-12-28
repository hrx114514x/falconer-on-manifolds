import Falconer.GraphBound
import Mathlib.Topology.MetricSpace.Antilipschitz

/-! The finite graph count after transferring one angular witness per
nonempty parent group. All geometric bounds are explicit inputs. -/

open Set

namespace Falconer

/-- If the variation bound controls a difference of projected points, the
constraint verified at the cap center transfers to a witness in that cap. -/
theorem witness_difference_le
    {E : Type*} [NormedAddCommGroup E]
    {A P : Type*} (B : P → A → E) (ω ω₀ : P) (x x₀ : A) {r η : ℝ}
    (hc : ‖B ω₀ x - B ω₀ x₀‖ ≤ r)
    (htransfer : ‖(B ω x - B ω x₀) - (B ω₀ x - B ω₀ x₀)‖ ≤ η) :
    ‖B ω x - B ω x₀‖ ≤ r + η := by
  have ht := norm_add_le
    ((B ω x - B ω x₀) - (B ω₀ x - B ω₀ x₀)) (B ω₀ x - B ω₀ x₀)
  rw [sub_add_cancel] at ht
  exact ht.trans ((add_le_add htransfer hc).trans_eq (add_comm η r))

/-- The first endpoint is counted group by group using one witness set
per nonempty parent. The witness need not be assigned to empty groups. -/
theorem card_candidates_le_of_group_witness {A P : Type*} [DecidableEq P]
    (candidates : Finset A) (parent : A → P) (parents : Finset P) (H : ℕ)
    (hparent : ∀ a ∈ candidates, parent a ∈ parents)
    (hwitness : ∀ p ∈ parents, (candidates.filter (fun a => parent a = p)).Nonempty →
      ∃ W : Finset A, candidates.filter (fun a => parent a = p) ⊆ W ∧ W.card ≤ H) :
    candidates.card ≤ parents.card * H := by
  apply cardinal_le_of_bounded_candidate_fibers candidates parent parents H hparent
  intro p hp
  by_cases hne : (candidates.filter (fun a => parent a = p)).Nonempty
  · obtain ⟨W,hsub,hc⟩ := hwitness p hp hne
    exact (Finset.card_le_card hsub).trans hc
  · simp [Finset.not_nonempty_iff_eq_empty.mp hne]

/-- A phase box in the scalar–angular coordinates has a controlled
physical diameter after applying the lower Lipschitz bound of the chart. -/
theorem phase_box_diameter {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    (φ : X → ℝ) (B : X → Y) (center : ℝ × Y) {x y : X} {r s C : ℝ}
    (hC : 0 ≤ C)
    (hInv : dist x y ≤ C * dist (φ x, B x) (φ y, B y))
    (hφx : |φ x - center.1| ≤ r) (hφy : |φ y - center.1| ≤ r)
    (hBx : dist (B x) center.2 ≤ s) (hBy : dist (B y) center.2 ≤ s) :
    dist x y ≤ C * (2 * max r s) := by
  have hx : dist (φ x,B x) center ≤ max r s := by
    rw [Prod.dist_eq, Real.dist_eq, max_le_iff]
    exact ⟨hφx.trans (le_max_left _ _), hBx.trans (le_max_right _ _)⟩
  have hy : dist (φ y,B y) center ≤ max r s := by
    rw [Prod.dist_eq, Real.dist_eq, max_le_iff]
    exact ⟨hφy.trans (le_max_left _ _), hBy.trans (le_max_right _ _)⟩
  apply hInv.trans (mul_le_mul_of_nonneg_left ?_ hC)
  simpa [two_mul] using
    (dist_triangle_right (φ x,B x) (φ y,B y) center).trans (add_le_add hx hy)

/-- Grouped candidate count times the integer-grid count for the second
endpoint, using the inverse Lipschitz bound of the phase box in each fiber. -/
theorem graph_degree_le_of_witness_and_phase_box
    {U A P X Y : Type*} [DecidableEq A] [DecidableEq P]
    [PseudoMetricSpace X] [PseudoMetricSpace Y] {d : ℕ}
    (edges : Finset U) (left : U → A) (candidates : Finset A)
    (parent : A → P) (parents : Finset P) (H k : ℕ)
    (hLeft : ∀ e ∈ edges, left e ∈ candidates)
    (hparent : ∀ a ∈ candidates, parent a ∈ parents)
    (hwitness : ∀ p ∈ parents, (candidates.filter (fun a => parent a = p)).Nonempty →
      ∃ W : Finset A, candidates.filter (fun a => parent a = p) ⊆ W ∧ W.card ≤ H)
    (point : U → X) (grid : U → Fin d → ℤ)
    (hInj : ∀ a ∈ candidates, InjOn grid (edges.filter (fun e => left e = a)).toSet)
    (φ : A → X → ℝ) (B : A → X → Y) (center : A → ℝ × Y)
    {r s C scale : ℝ} (hC : 0 ≤ C) (hscale : 0 ≤ scale)
    (hscalar : ∀ e ∈ edges, |φ (left e) (point e) - (center (left e)).1| ≤ r)
    (hangular : ∀ e ∈ edges, dist (B (left e) (point e)) (center (left e)).2 ≤ s)
    (hInv : ∀ e ∈ edges, ∀ e' ∈ edges, left e = left e' →
      dist (point e) (point e') ≤ C * dist
        (φ (left e) (point e), B (left e) (point e))
        (φ (left e) (point e'), B (left e) (point e')))
    (hgrid : ∀ e ∈ edges, ∀ e' ∈ edges, left e = left e' →
      ∀ i, ((|grid e i - grid e' i| : ℤ) : ℝ) ≤ scale * dist (point e) (point e'))
    (hsize : scale * (C * (2 * max r s)) ≤ (k : ℝ)) :
    edges.card ≤ (parents.card * H) * (2 * k + 1) ^ d := by
  refine (cardinal_le_of_grid_fibers edges left grid candidates k hLeft hInj ?_).trans ?_
  · intro e he e' he' hsame i
    have hph := phase_box_diameter (φ (left e)) (B (left e)) (center (left e)) hC
      (hInv e he e' he' hsame) (hscalar e he) (by rw [hsame]; exact hscalar e' he')
      (hangular e he) (by rw [hsame]; exact hangular e' he')
    have hg := (hgrid e he e' he' hsame i).trans
      ((mul_le_mul_of_nonneg_left hph hscale).trans hsize)
    exact_mod_cast hg
  · exact Nat.mul_le_mul_right _ (card_candidates_le_of_group_witness
      candidates parent parents H hparent hwitness)

end Falconer
