import Falconer.RenGraphNiceTransfers

namespace Falconer
noncomputable section
open Classical Finset Set
variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)

theorem renGraphNiceGeometry_widen
    (b : OrthonormalBasis (Fin d) ℝ E) (δ B C B' C' : ℝ) (hδ : 0 ≤ δ)
    (hB : B ≤ B') (hC : C ≤ C')
    (o : Fin d→ℝ) (P : Finset (Fin d→ℤ)) (T : Finset (RenGraphNetTube d))
    (F : (Fin d→ℤ)→Finset (RenGraphNetTube d)) (D : ℕ)
    (h : renGraphNiceGeometry b δ B C o P T F D) :
    renGraphNiceGeometry b δ B' C' o P T F D := by
  refine ⟨h.1,h.2.1,fun p hp=>(h.2.2.1 p hp).trans hB,h.2.2.2.1,?_⟩
  intro p hp
  obtain ⟨hsub,hcard,hhit⟩ := h.2.2.2.2 p hp
  refine ⟨hsub,hcard,?_⟩
  intro t ht i
  exact (hhit t ht i).trans (mul_le_mul_of_nonneg_right hC hδ)

/-- Enlarging the physical tube test width only makes actual plate
containment harder. In particular all original rank profile constants
remain valid with the fixed larger width used by the regular theorem. -/
theorem renGraphPlateProfile_widen
    (b : OrthonormalBasis (Fin d) ℝ E) (δ C C' : ℝ) (hδ : 0 ≤ δ) (hC : C ≤ C')
    (P : Finset (Fin d→ℤ)) (F : (Fin d→ℤ)→Finset (RenGraphNetTube d))
    (D rank : ℕ) (K s : ℝ) (h : renGraphPlateProfile b δ C P F D rank K s) :
    renGraphPlateProfile b δ C' P F D rank K s := by
  intro p hp c W hW r hr h1
  have he : (2*(d:ℝ)*(C+1))*δ ≤ (2*(d:ℝ)*(C'+1))*δ :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (add_le_add_right hC 1) (by positivity)) hδ
  have hsub : renGraphLocalPlateTest b δ ((2*(d:ℝ)*(C'+1))*δ) c W r (F p) ⊆
      renGraphLocalPlateTest b δ ((2*(d:ℝ)*(C+1))*δ) c W r (F p) := by
    intro t ht
    unfold renGraphLocalPlateTest renPlateTubeBand at *
    obtain ⟨htF,htP⟩ := Finset.mem_filter.mp ht
    refine Finset.mem_filter.mpr ⟨htF,?_⟩
    intro y hy
    obtain ⟨s,hs,hys⟩ := hy
    exact htP y ⟨s,hs,hys.trans he⟩
  exact (by exact_mod_cast Finset.card_le_card hsub : _  ≤  _).trans (h p hp c W hW r hr h1)

end
end Falconer
