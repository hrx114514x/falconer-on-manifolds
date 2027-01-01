import Falconer.WitnessGraph

/-! The retained adjacency in the eikonal proof, §4 condition (C).
The phase maps are evaluated at the two cap centers; activity refers to
the entire corresponding cell–cap incidence. -/

namespace Falconer
open Set

/-- Both angular comparisons and the single combined scalar comparison. -/
def RetainedAdj {A D E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    (active₁ : A → Prop) (active₂ : D → Prop) (φ₁ : A → ℝ) (φ₂ : D → ℝ)
    (B₁ : A → E) (B₂ : D → F) (τ : ℝ) (u v : A × D) : Prop :=
  active₁ u.1 ∧ active₂ u.2 ∧ active₁ v.1 ∧ active₂ v.2 ∧
    ‖B₁ u.1 - B₁ v.1‖ ≤ τ ∧ ‖B₂ u.2 - B₂ v.2‖ ≤ τ ∧
    |(φ₁ u.1 - φ₁ v.1) + (φ₂ u.2 - φ₂ v.2)| ≤ τ

theorem retainedAdj_symm {A D E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    (active₁ : A → Prop) (active₂ : D → Prop) (φ₁ : A → ℝ) (φ₂ : D → ℝ)
    (B₁ : A → E) (B₂ : D → F) (τ : ℝ) :
    Symmetric (RetainedAdj active₁ active₂ φ₁ φ₂ B₁ B₂ τ) := by
  rintro u v ⟨hu₁,hu₂,hv₁,hv₂,h₁,h₂,h⟩
  refine ⟨hv₁,hv₂,hu₁,hu₂,?_,?_,?_⟩
  · rwa [norm_sub_rev]
  · rwa [norm_sub_rev]
  · rw [show φ₁ v.1 - φ₁ u.1 + (φ₂ v.2 - φ₂ u.2) =
        -(φ₁ u.1 - φ₁ v.1 + (φ₂ u.2 - φ₂ v.2)) by ring, abs_neg]
    exact h

/-- Fixing a retained column's left endpoint makes the right endpoint lie
in a scalar–angular phase box. The scalar center includes the left shift. -/
theorem retainedAdj_right_box {A D E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    {active₁ : A → Prop} {active₂ : D → Prop} {φ₁ : A → ℝ} {φ₂ : D → ℝ}
    {B₁ : A → E} {B₂ : D → F} {τ : ℝ} {u v : A × D}
    (h : RetainedAdj active₁ active₂ φ₁ φ₂ B₁ B₂ τ u v) :
    |φ₂ v.2 - (φ₂ u.2 + φ₁ u.1 - φ₁ v.1)| ≤ τ ∧
    dist (B₂ v.2) (B₂ u.2) ≤ τ := by
  refine ⟨?_, ?_⟩
  · rw [show φ₂ v.2 - (φ₂ u.2 + φ₁ u.1 - φ₁ v.1) =
      -(φ₁ u.1 - φ₁ v.1 + (φ₂ u.2 - φ₂ v.2)) by ring, abs_neg]
    exact h.2.2.2.2.2.2
  · rw [dist_eq_norm, norm_sub_rev]
    exact h.2.2.2.2.2.1

/-- Retained degree with the left endpoint counted by a witnessed parallel
test, and the right via its fixed-center inverse phase map and grid.
The transfer premise concerns a difference between two same-parent
candidates, not the absolute angular variation of either candidate. -/
theorem retainedAdj_degree_le
    {A D P Ω X E F : Type*} [DecidableEq A] [DecidableEq D] [DecidableEq P]
    [PseudoMetricSpace X] [NormedAddCommGroup E] [NormedAddCommGroup F] {d : ℕ}
    (cols : Finset (A × D)) (u : A × D)
    (active₁ : A → Prop) (active₂ : D → Prop) (φ₁ : A → ℝ) (φ₂ : X → ℝ)
    (B₁ : Ω → A → E) (ω₀ : Ω) (B₂ : X → F) (point : D → X)
    (parent : A → P) (parents : Finset P) (H k : ℕ)
    (grid : D → Fin d → ℤ)
    {τ η W C scale : ℝ} (hC : 0 ≤ C) (hscale : 0 ≤ scale)
    (hwidth : τ + τ + η ≤ W) (hsize : scale * (C * (2 * τ)) ≤ (k : ℝ))
    (hparents : ∀ v ∈ cols, parent v.1 ∈ parents)
    (htransfer : ∀ a, active₁ a → ∃ ω : Ω, ∃ allowed : Finset A,
      allowed.card ≤ H ∧ (∀ b, parent b = parent a →
        ‖(B₁ ω b - B₁ ω a) - (B₁ ω₀ b - B₁ ω₀ a)‖ ≤ η) ∧
      (∀ b, parent b = parent a → ‖B₁ ω b - B₁ ω a‖ ≤ W → b ∈ allowed))
    (hInj : Function.Injective grid)
    (hInv : ∀ b b', dist (point b) (point b') ≤ C *
      dist (φ₂ (point b), B₂ (point b)) (φ₂ (point b'), B₂ (point b')))
    (hgrid : ∀ b b' i, ((|grid b i - grid b' i| : ℤ) : ℝ) ≤
      scale * dist (point b) (point b')) :
    letI : DecidablePred (RetainedAdj active₁ active₂ φ₁
      (φ₂ ∘ point) (B₁ ω₀) (B₂ ∘ point) τ u) := Classical.decPred _
    (cols.filter (RetainedAdj active₁ active₂ φ₁
      (φ₂ ∘ point) (B₁ ω₀) (B₂ ∘ point) τ u)).card ≤
      (parents.card * H) * (2 * k + 1) ^ d := by
  classical
  let adj := RetainedAdj active₁ active₂ φ₁ (φ₂ ∘ point) (B₁ ω₀) (B₂ ∘ point) τ u
  let edges := cols.filter adj
  let cand := edges.image Prod.fst
  have hj : ∀ v ∈ edges, v ∈ cols ∧ adj v := fun v hv => Finset.mem_filter.mp hv
  refine graph_degree_le_of_witness_and_phase_box edges Prod.fst cand parent parents H k
    (fun v hv => Finset.mem_image_of_mem _ hv) ?_ ?_
    (point ∘ Prod.snd) (grid ∘ Prod.snd) ?_
    (fun _ => φ₂) (fun _ => B₂)
    (fun a => (φ₂ (point u.2) + φ₁ u.1 - φ₁ a, B₂ (point u.2)))
    (r := τ) (s := τ) hC hscale ?_ ?_ (fun v _ v' _ _ => hInv v.2 v'.2)
    (fun v _ v' _ _ => hgrid v.2 v'.2) (by simpa using hsize)
  · intro a ha
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp ha
    exact hparents v (hj v hv).1
  · intro p _ hne
    obtain ⟨a, ha⟩ := hne
    obtain ⟨ha, hp⟩ := Finset.mem_filter.mp ha
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp ha
    have hadj := (hj v hv).2
    obtain ⟨ω, allowed, hc, ht, hm⟩ := htransfer v.1 hadj.2.2.1
    refine ⟨allowed, ?_, hc⟩
    intro b hb
    obtain ⟨hb, hbp⟩ := Finset.mem_filter.mp hb
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hb
    have heq : parent w.1 = parent v.1 := hbp.trans hp.symm
    have hv₁ : ‖B₁ ω₀ u.1 - B₁ ω₀ v.1‖ ≤ τ := hadj.2.2.2.2.1
    have hw₁ : ‖B₁ ω₀ u.1 - B₁ ω₀ w.1‖ ≤ τ := (hj w hw).2.2.2.2.2.1
    have hs : ‖B₁ ω₀ w.1 - B₁ ω₀ v.1‖ ≤ τ + τ := by
      rw [← dist_eq_norm]
      apply (dist_triangle _ (B₁ ω₀ u.1) _).trans
      rw [dist_comm (B₁ ω₀ w.1), dist_eq_norm, dist_eq_norm]
      exact add_le_add hw₁ hv₁
    exact hm _ heq ((witness_difference_le B₁ ω ω₀ _ _ hs (ht _ heq)).trans hwidth)
  · intro a _ v hv v' hv' heq
    have h1 := (Finset.mem_filter.mp (Finset.mem_coe.mp hv)).2
    have h1' := (Finset.mem_filter.mp (Finset.mem_coe.mp hv')).2
    exact Prod.ext (h1.trans h1'.symm) (hInj heq)
  · intro v hv
    exact (retainedAdj_right_box (hj v hv).2).1
  · intro v hv
    exact (retainedAdj_right_box (hj v hv).2).2

/-- Reversing the two endpoint families leaves the retained test unchanged. -/
theorem retainedAdj_swap_iff {A D E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    (active₁ : A → Prop) (active₂ : D → Prop) (φ₁ : A → ℝ) (φ₂ : D → ℝ)
    (B₁ : A → E) (B₂ : D → F) (τ : ℝ) (u v : A × D) :
    RetainedAdj active₂ active₁ φ₂ φ₁ B₂ B₁ τ u.swap v.swap ↔
    RetainedAdj active₁ active₂ φ₁ φ₂ B₁ B₂ τ u v := by
  simp only [RetainedAdj, Prod.fst_swap, Prod.snd_swap]
  rw [add_comm (φ₂ u.2 - φ₂ v.2)]
  tauto

/-- The two choices of which endpoint to count by witnesses give
independent bounds on the same degree, so one takes their minimum. -/
theorem retainedAdj_card_le_min {A D E F : Type*}
    [NormedAddCommGroup E] [NormedAddCommGroup F]
    (cols : Finset (A × D)) (active₁ : A → Prop) (active₂ : D → Prop)
    (φ₁ : A → ℝ) (φ₂ : D → ℝ) (B₁ : A → E) (B₂ : D → F) (τ : ℝ)
    (u : A × D) {N₁ N₂ : ℕ} :
    letI := Classical.propDecidable
    (cols.filter (RetainedAdj active₁ active₂ φ₁ φ₂ B₁ B₂ τ u)).card ≤ N₁ →
    ((cols.map (Equiv.prodComm A D).toEmbedding).filter
      (RetainedAdj active₂ active₁ φ₂ φ₁ B₂ B₁ τ u.swap)).card ≤ N₂ →
    (cols.filter (RetainedAdj active₁ active₂ φ₁ φ₂ B₁ B₂ τ u)).card ≤ min N₁ N₂ := by
  classical
  intro h₁ h₂
  refine le_min h₁ (le_trans ?_ h₂)
  let e := (Equiv.prodComm A D).toEmbedding
  rw [← Finset.card_map e]
  apply Finset.card_le_card
  intro w hw
  obtain ⟨v, hv, rfl⟩ := Finset.mem_map.mp hw
  obtain ⟨hvc, hva⟩ := Finset.mem_filter.mp hv
  exact Finset.mem_filter.mpr ⟨Finset.mem_map.mpr ⟨v, hvc, rfl⟩,
    (retainedAdj_swap_iff active₁ active₂ φ₁ φ₂ B₁ B₂ τ u v).mpr hva⟩

end Falconer
