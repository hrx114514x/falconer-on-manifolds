import Falconer.ActualBCanonicalLattice
import Falconer.ActualRetainedCellCount
import Falconer.ActualBCanonicalOccupied
import Falconer.ActualLiteralNamedNearGrid

open Set MeasureTheory Metric
open scoped ENNReal
namespace Falconer
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E] [MeasurableSpace E] [BorelSpace E] {d : ℕ}

/-- The original half-open cell and its concrete integer-address cell
are identical. The midpoint translate in the lattice ball comparison
cancels in distances; the cell origin remains the exact lower corner. -/
theorem canonical_floor_cell_eq
    (b : OrthonormalBasis (Fin d) ℝ E) (o : E) (C : FrostmanCube d)
    (P : List (Fin d→Bool)) :
    retainedPhysicalCell b (suffixCanonicalFloorOrigin b o C) (C.side/(2:ℝ)^P.length)
      (FrostmanCube.code P)=suffixPhysicalCube b o (C.descend P) := by
  ext x
  change (∀ i,(C.side/(2:ℝ)^P.length)*(FrostmanCube.code P i:ℝ)≤
    nearShellCoordinates b (suffixCanonicalFloorOrigin b o C) x i ∧
    nearShellCoordinates b (suffixCanonicalFloorOrigin b o C) x i<
      (C.side/(2:ℝ)^P.length)*((FrostmanCube.code P i:ℝ)+1)) ↔ _
  change _ ↔ (∀ i,(C.descend P).origin i≤nearShellCoordinates b o x i ∧
    nearShellCoordinates b o x i<(C.descend P).origin i+(C.descend P).side)
  simp only [suffixCanonicalFloor_coord,C.descend_origin,C.descend_side]
  constructor
  · intro H i
    exact ⟨by linarith [H i |>.1],by linarith [H i |>.2]⟩
  · intro H i
    exact ⟨by linarith [H i |>.1],by linarith [H i |>.2]⟩

/-- Actual occupied depth-p centers inside a ball at coarse depth j,
with the genuine original class masses at j and p. The exact
code-to-cell and integer-parent identities supply the packing bound,
with no assumed ball count. -/
theorem actual_class_prefix_ball_count
    (μ : Measure E) (b : OrthonormalBasis (Fin d) ℝ E) (o : E) (C : FrostmanCube d)
    {N p j : ℕ} (hj : j≤p) (hp : p≤N) (leaves : Finset (FrostmanCube.GridLeaf d N))
    (a : bCanonicalOccupiedPrefixes leaves p) {Rball L U : ℝ}
    (hRball : 0≤Rball) (hL : 0<L) (hU : 0≤U)
    (hfine : ∀ l : bCanonicalOccupiedPrefixes leaves p, ENNReal.ofReal L≤
      μ (suffixPhysicalCube b o (C.descend l.val)))
    (hcoarse : ∀ l : bCanonicalOccupiedPrefixes leaves p,
      μ (suffixPhysicalCube b o (C.descend (l.val.take j)))≤ENNReal.ofReal U) :
    (((Finset.univ : Finset (bCanonicalOccupiedPrefixes leaves p)).filter
      (fun l=>dist (suffixPhysicalCentre b o (C.descend l.val))
        (suffixPhysicalCentre b o (C.descend a.val))≤Rball*(C.side/(2:ℝ)^j))).card:ℝ)≤
      (2*(Rball+2)+1)^d*U/L := by
  classical
  let S := (Finset.univ : Finset (bCanonicalOccupiedPrefixes leaves p)).image
    (fun l=>FrostmanCube.code l.val)
  let h := C.side/(2:ℝ)^p
  let o' := suffixCanonicalFloorOrigin b o C
  let o'' := suffixCanonicalLatticeOrigin b o C p
  have hpos : 0<h := div_pos C.pos (by positivity)
  have hlen (l:bCanonicalOccupiedPrefixes leaves p) : l.val.length=p := by
    exact bCanonicalOccupied_length leaves p hp l
  have hh : h*(2:ℝ)^(p-j)=C.side/(2:ℝ)^j := by
    dsimp [h]
    rw [show p=p-j+j by omega,pow_add]
    field_simp <;> ring
  have hf (z:Fin d→ℤ) (hz:z∈S) : ENNReal.ofReal L≤μ (retainedPhysicalCell b o' h z) := by
    obtain ⟨l,hl,rfl⟩ := Finset.mem_image.mp hz
    dsimp [h,o']
    have H := canonical_floor_cell_eq b o C l.val
    rw [hlen l] at H
    rw [H]
    exact hfine l
  have hc (z:Fin d→ℤ) (hz:z∈S) : μ (retainedPhysicalCell b o' (h*(2:ℝ)^(p-j))
        (retainedPhysicalParent (p-j) z))≤ENNReal.ofReal U := by
    obtain ⟨l,hl,rfl⟩ := Finset.mem_image.mp hz
    rw [hh]
    have he : retainedPhysicalParent (p-j) (FrostmanCube.code l.val)=FrostmanCube.code (l.val.take j) := by
      funext i
      have H := FrostmanCube.code_parent_div l.val j (by rw [hlen]; exact hj) i
      rw [hlen l] at H
      exact H
    rw [he]
    have hn : (l.val.take j).length=j := by simp [hlen,min_eq_left hj]
    have H := canonical_floor_cell_eq b o C (l.val.take j)
    rw [hn] at H
    rw [show o'=suffixCanonicalFloorOrigin b o C from rfl,H]
    exact hcoarse l
  have hm := retainedPhysicalCell_ball_count μ b o' hpos (p-j) S (FrostmanCube.code a.val) Rball hRball hL hU hf hc
  have hdist (l:bCanonicalOccupiedPrefixes leaves p) :
      dist (retainedGridCenter b o' h (FrostmanCube.code l.val))
        (retainedGridCenter b o' h (FrostmanCube.code a.val))=
      dist (suffixPhysicalCentre b o (C.descend l.val)) (suffixPhysicalCentre b o (C.descend a.val)) := by
    rw [←suffixCanonicalLattice_center b o C l.val p (hlen l),
      ←suffixCanonicalLattice_center b o C a.val p (hlen a)]
    simp [retainedGridCenter,dist_add_left,h]
  let Uset := (Finset.univ : Finset (bCanonicalOccupiedPrefixes leaves p)).filter
      (fun l=>dist (suffixPhysicalCentre b o (C.descend l.val))
        (suffixPhysicalCentre b o (C.descend a.val))≤Rball*(C.side/(2:ℝ)^j))
  have hinj : Function.Injective (fun l : bCanonicalOccupiedPrefixes leaves p=>FrostmanCube.code l.val) := by
    intro x y hxy
    exact Subtype.ext (C.code_inj_at_depth x.val y.val ((hlen x).trans (hlen y).symm) hxy)
  have he : (S.filter fun z=>dist (retainedGridCenter b o' h z)
      (retainedGridCenter b o' h (FrostmanCube.code a.val))≤Rball*(h*(2:ℝ)^(p-j)))=
      Uset.image (fun l=>FrostmanCube.code l.val) := by
    ext z
    constructor
    · rintro hz
      obtain ⟨hz,hzb⟩ := Finset.mem_filter.mp hz
      obtain ⟨l,hl,rfl⟩ := Finset.mem_image.mp hz
      rw [hdist,hh] at hzb
      exact Finset.mem_image.mpr ⟨l,Finset.mem_filter.mpr ⟨hl,hzb⟩,rfl⟩
    · rintro hz
      obtain ⟨l,hl,rfl⟩ := Finset.mem_image.mp hz
      obtain ⟨hl,hzb⟩ := Finset.mem_filter.mp hl
      exact Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hl,by rw [hdist,hh]; exact hzb⟩
  rw [he,Finset.card_image_of_injective _ hinj] at hm
  exact hm

end
end Falconer
