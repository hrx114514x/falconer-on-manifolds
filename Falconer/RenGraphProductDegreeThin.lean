import Falconer.RenGraphProductHit

namespace Falconer
noncomputable section
open Classical Finset
variable {d : ℕ}

/-- Thin each original local incidence family exactly to D tubes,
without changing any actual geometric incidence or tube label. -/
theorem renGraph_product_degree_thin
    (P : Finset (Fin d→ℤ)) (F : (Fin d→ℤ)→Finset (RenGraphNetTube d)) (D : ℕ)
    (hD : ∀ p∈P,D≤(F p).card) :
    ∃ G : (Fin d→ℤ)→Finset (RenGraphNetTube d),
      (∀ p,G p⊆F p) ∧ ∀ p∈P,(G p).card=D := by
  have hlocal : ∀ p∈P,∃ A⊆F p,A.card=D := fun p hp=>Finset.exists_subset_card_eq (hD p hp)
  let G := fun p=>if hp : p∈P then Classical.choose (hlocal p hp) else ∅
  refine ⟨G,?_,?_⟩
  · intro p; by_cases hp : p∈P
    · simpa [G,hp] using (Classical.choose_spec (hlocal p hp)).1
    · simp [G,hp]
  · intro p hp
    simpa [G,hp] using (Classical.choose_spec (hlocal p hp)).2

end
end Falconer
