import Falconer.ActualLiteralFarOccupationAE
import Falconer.ActualLiteralNamedFarBandGeometry

open Set Metric MeasureTheory
open scoped ENNReal
namespace Falconer
noncomputable section
open Classical
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {d N : ℕ}

theorem actualLiteralOccupiedFloorCodes_occupied
    (basis : OrthonormalBasis (Fin d) ℝ E) (o : E) (C : FrostmanCube d)
    (leaves : Finset (FrostmanCube.GridLeaf d N)) (a b : ℕ) (hb : b≤N)
    (P : List (Fin d→Bool)) (z : Fin d→ℤ)
    (hz : z∈actualLiteralOccupiedFloorCodes leaves a b P) :
    ∃ x∈SuffixParent basis o C P,
       nearShellAddress basis (suffixCanonicalFloorOrigin basis o C) (C.side/(2:ℝ)^b) x=z := by
  obtain ⟨l,hl,rfl⟩ := Finset.mem_image.mp hz
  let x := suffixPhysicalCentre basis o (C.descend l)
  have hx : x∈SuffixParent basis o C l := suffixPhysicalCentre_mem basis o _
  have H := C.descend_take_subset l a hx
  rw [bCanonicalParent_take leaves a b P ⟨l,hl⟩] at H
  exact ⟨x,H,(suffixCanonicalFloor_address_iff basis o C l b
    (bCanonicalParent_length leaves a b hb P ⟨l,hl⟩) x).mpr hx⟩

theorem actualLiteralOccupiedFarQuads_nonempty
    (basis : OrthonormalBasis (Fin d) ℝ E) (o : E) (C : FrostmanCube d)
    (leaves : Finset (FrostmanCube.GridLeaf d N)) (a b : ℕ) (hb : b≤N)
    (P Q : List (Fin d→Bool)) (hP : (actualLiteralOccupiedFloorCodes leaves a b P).Nonempty)
    (hQ : (actualLiteralOccupiedFloorCodes leaves a b Q).Nonempty) (L : ℝ) (hL : 0≤L) :
    let o' := suffixCanonicalFloorOrigin basis o C
    let h := C.side/(2:ℝ)^b
    (actualNamedFarCoarseQuads basis o' o' h L (SuffixParent basis o C P) (SuffixParent basis o C Q)
      (actualLiteralOccupiedFloorCodes leaves a b P) (actualLiteralOccupiedFloorCodes leaves a b Q)).Nonempty := by
  dsimp only
  obtain ⟨p,hp⟩ := hP
  obtain ⟨q,hq⟩ := hQ
  obtain ⟨x,hx,he₁⟩ := actualLiteralOccupiedFloorCodes_occupied basis o C leaves a b hb P p hp
  obtain ⟨y,hy,he₂⟩ := actualLiteralOccupiedFloorCodes_occupied basis o C leaves a b hb Q q hq
  refine ⟨((p,q),(p,q)),Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
    ⟨Finset.mem_product.mpr ⟨hp,hq⟩,Finset.mem_product.mpr ⟨hp,hq⟩⟩,((x,x),(y,y)),?_⟩⟩
  refine ⟨⟨⟨⟨hx,he₁⟩,⟨hx,he₁⟩⟩,⟨⟨hy,he₂⟩,⟨hy,he₂⟩⟩⟩,?_⟩
  change dist x x≤_ ∧ dist y y≤_
  simp only [dist_self]
  constructor <;> exact mul_nonneg hL (div_nonneg C.pos.le (by positivity))

theorem actualFarBandCanonicalClose
    (C : FrostmanCube d) (a j : ℕ) (haj : a≤j) :
    actualFarDyadicBand (E:=E) j ⊆ actualFarCoarseClose (2/C.side) (C.side/(2:ℝ)^(actualFarBandChildDepth a j)) := by
  have h := actualFarBandChildDepth_close (E:=E) a j haj
  have he : (2/C.side)*(C.side/(2:ℝ)^(actualFarBandChildDepth a j))=
      2*(2:ℝ)^(-(actualFarBandChildDepth a j:ℝ)) := by
    rw [Real.rpow_neg (by norm_num),Real.rpow_natCast]
    field_simp [C.pos.ne']
  intro z hz
  obtain ⟨h₁,h₂⟩ := h hz
  exact ⟨by simpa only [he] using h₁,by simpa only [he] using h₂⟩

end
end Falconer
