import Falconer.ActualBCanonicalLattice
import Falconer.ActualSuffixCanonicalGrid
import Mathlib.Data.Vector.Basic

open Set
open scoped BigOperators
namespace Falconer
noncomputable section
variable {d : ℕ}

/-- For the actual lattice restricted to a single depth-a original
cell, only 2^(d(g-a)) depth-g parent prefixes are possible. This is
the precise B graph parent-group count, not a count on a new grid. -/
theorem bCanonical_parent_card {L : Type} [Fintype L] [DecidableEq L]
    (path : L→List (Fin d→Bool)) (a g p : ℕ) (ha : a≤g) (hg : g≤p)
    (hlen : ∀ l,(path l).length=p) (parent : List (Fin d→Bool))
    (hparent : ∀ l,(path l).take a=parent) :
    ((Finset.univ : Finset L).image
      (fun l i => FrostmanCube.code (path l) i/(2:ℤ)^(p-g))).card ≤ 2^(d*(g-a)) := by
  classical
  letI : Finite (FrostmanCube.GridLeaf d (g-a)) := Finite.of_injective
    (Equiv.vectorEquivFin (Fin d→Bool) (g-a)) (Equiv.vectorEquivFin _ _).injective
  letI := Fintype.ofFinite (FrostmanCube.GridLeaf d (g-a))
  let tail : L→FrostmanCube.GridLeaf d (g-a) := fun l =>
    ⟨((path l).take g).drop a,by rw [List.length_drop,List.length_take,hlen,min_eq_left hg]⟩
  let target : FrostmanCube.GridLeaf d (g-a)→Fin d→ℤ := fun z i =>
    (2:ℤ)^(g-a)*FrostmanCube.code parent i+FrostmanCube.code z.val i
  have hCode (l : L) : (fun i => FrostmanCube.code (path l) i/(2:ℤ)^(p-g))=target (tail l) := by
    funext i
    rw [show p-g=(path l).length-g by rw [hlen],
      FrostmanCube.code_parent_div (path l) g (by rw [hlen]; exact hg)]
    change FrostmanCube.code ((path l).take g) i = (2:ℤ)^(g-a)*FrostmanCube.code parent i+FrostmanCube.code (tail l).val i
    have he : (path l).take g=parent++(tail l).val := by
      conv_lhs => rw [←List.take_append_drop a ((path l).take g)]
      rw [List.take_take,min_eq_left ha,hparent]
    rw [he,FrostmanCube.code_append_exact,(tail l).property]
  have hsub : (Finset.univ : Finset L).image
      (fun l i => FrostmanCube.code (path l) i/(2:ℤ)^(p-g)) ⊆
      (Finset.univ : Finset (FrostmanCube.GridLeaf d (g-a))).image target := by
    intro z hz
    obtain ⟨l,hl,rfl⟩ := Finset.mem_image.mp hz
    exact Finset.mem_image.mpr ⟨tail l,Finset.mem_univ _,(hCode l).symm⟩
  have hcard : Fintype.card (FrostmanCube.GridLeaf d (g-a))=2^(d*(g-a)) := by
    calc
      _ = Fintype.card (Fin (g-a)→Fin d→Bool) := Fintype.card_congr (show
        FrostmanCube.GridLeaf d (g-a) ≃ (Fin (g-a)→Fin d→Bool) from Equiv.vectorEquivFin _ _)
      _ = _ := by simp [pow_mul]
  exact ((Finset.card_le_card hsub).trans (Finset.card_image_le)).trans_eq (by simpa using hcard)

end
end Falconer
