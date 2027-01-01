import Falconer.ActualDescentRepresentativeCharges

open Set
open scoped BigOperators
namespace Falconer
noncomputable section

/-- Exact angular-episode accounting: each high step enters the
angular state, each far step leaves it, and every other step
preserves the type of state. -/
theorem actualDescent_far_episode_count
    (kind : ℕ→FalconerStep) (angular : ℕ→Bool) (n : ℕ)
    (hhigh : ∀ j<n, kind j=.high → angular j=false ∧ angular (j+1)=true)
    (hfar : ∀ j<n, kind j=.far → angular j=true ∧ angular (j+1)=false)
    (hother : ∀ j<n, kind j≠.high → kind j≠.far → angular (j+1)=angular j) :
    ((Finset.range n).filter (fun j => kind j=.far)).card ≤
      1+((Finset.range n).filter (fun j => kind j=.high)).card := by
  let H := fun j => if kind j=.high then 1 else (0:ℕ)
  let F := fun j => if kind j=.far then 1 else (0:ℕ)
  let b := fun j => if angular j then 1 else (0:ℕ)
  have hs : ∀ j<n, F j+b (j+1)=H j+b j := by
    intro j hj
    by_cases hh : kind j=.high
    · obtain ⟨h₁,h₂⟩ := hhigh j hj hh
      simp [H,F,b,hh,h₁,h₂]
    · by_cases hf : kind j=.far
      · obtain ⟨h₁,h₂⟩ := hfar j hj hf
        simp [H,F,b,hf,h₁,h₂]
      · simp [H,F,b,hh,hf,hother j hj hh hf]
  have hsum : ∀ m≤n, (∑ j∈Finset.range m,F j)+b m =
      (∑ j∈Finset.range m,H j)+b 0 := by
    intro m hm
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ,Finset.sum_range_succ]
      have hh := hs m (by omega)
      have hi := ih (by omega)
      omega
  have hF : (∑ j∈Finset.range n,F j)=((Finset.range n).filter (fun j => kind j=.far)).card := by
    dsimp [F]
    rw [← Finset.sum_filter]
    simp
  have hH : (∑ j∈Finset.range n,H j)=((Finset.range n).filter (fun j => kind j=.high)).card := by
    dsimp [H]
    rw [← Finset.sum_filter]
    simp
  have hh := hsum n le_rfl
  rw [hF,hH] at hh
  have hb : b 0≤1 := by dsimp [b]; split <;> decide
  omega

/-- Near steps charged to a reached original representative are
injectively paid by the actual representative set. Every other near
step is paired with its next direct step or is the last step.
This eliminates the abstract near-step count premise. -/
theorem actualDescent_near_count
    (A : ℕ→ℝ) (q N n : ℕ) (a : ℕ→ℕ) (kind : ℕ→FalconerStep)
    (hmono : ∀ j<n, a j≤a (j+1))
    (hnear : ∀ j<n, kind j=.near →
      (∃ p∈actualDescentRepresentatives A q N, a j<p ∧ p≤a (j+1)) ∨
      (j+1<n ∧ kind (j+1)=.direct) ∨ j+1=n) :
    ((Finset.range n).filter (fun j => kind j=.near)).card ≤
      (actualDescentRepresentatives A q N).card+
      ((Finset.range n).filter (fun j => kind j=.direct)).card+1 := by
  classical
  let S := (Finset.range n).filter (fun j => kind j=.near)
  let T := actualDescentRepresentatives A q N
  let charged : ℕ→Prop := fun j => ∃ p∈T, a j<p ∧ p≤a (j+1)
  let C := S.filter charged
  let U := S.filter (fun j => ¬charged j ∧ j+1<n)
  let V := S.filter (fun j => ¬charged j ∧ ¬j+1<n)
  let D := (Finset.range n).filter (fun j => kind j=.direct)
  let charge := fun j => if h : charged j then Classical.choose h else 0
  have hpC : ∀ j∈C, charge j∈T ∧ a j<charge j ∧ charge j≤a (j+1) := by
    intro j hj
    have hh := (Finset.mem_filter.mp hj).2
    simpa [charge,hh] using (Classical.choose_spec hh)
  have hCsub : C⊆Finset.range n := fun j hj => (Finset.mem_filter.mp (Finset.mem_filter.mp hj).1).1
  have hC : C.card≤T.card := descent_representative_count C T charge
    (fun j hj => (hpC j hj).1)
    (actualDescent_charges_injective a n hmono C hCsub charge (fun j hj => (hpC j hj).2))
  have hU : U.card≤D.card := by
    apply Finset.card_le_card_of_injOn (fun j => j+1)
    · intro j hj
      obtain ⟨hjS,hnot,hjn⟩ := Finset.mem_filter.mp hj
      have H := hnear j (Finset.mem_range.mp (Finset.mem_filter.mp hjS).1) (Finset.mem_filter.mp hjS).2
      rcases H with H|H|H
      · exact (hnot H).elim
      · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr H.1,H.2⟩
      · omega
    · intro j hj k hk he
      change j+1=k+1 at he
      omega
  have hV : V.card≤1 := by
    apply Finset.card_le_one.mpr
    intro j hj k hk
    have Hj := Finset.mem_filter.mp hj
    have Hk := Finset.mem_filter.mp hk
    have hjn := Finset.mem_range.mp (Finset.mem_filter.mp Hj.1).1
    have hkn := Finset.mem_range.mp (Finset.mem_filter.mp Hk.1).1
    have hnj := Hj.2.2
    have hnk := Hk.2.2
    omega
  have hcover : S=C∪U∪V := by
    ext j
    constructor
    · intro hj
      by_cases h : charged j
      · exact Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inl (Finset.mem_filter.mpr ⟨hj,h⟩))))
      · by_cases hh : j+1<n
        · exact Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inr (Finset.mem_filter.mpr ⟨hj,h,hh⟩))))
        · exact Finset.mem_union.mpr (Or.inr (Finset.mem_filter.mpr ⟨hj,h,hh⟩))
    · intro hj
      rcases Finset.mem_union.mp hj with hj|hj
      · rcases Finset.mem_union.mp hj with hj|hj
        · exact (Finset.mem_filter.mp hj).1
        · exact (Finset.mem_filter.mp hj).1
      · exact (Finset.mem_filter.mp hj).1
  have hcard : S.card≤C.card+U.card+V.card := by
    rw [hcover]
    exact (Finset.card_union_le _ _).trans (add_le_add_right (Finset.card_union_le _ _) _)
  change S.card≤T.card+D.card+1
  exact hcard.trans (by omega)

end
end Falconer
