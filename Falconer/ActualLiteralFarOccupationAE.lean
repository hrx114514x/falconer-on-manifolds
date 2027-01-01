import Falconer.ActualLiteralCanonicalSupport
import Falconer.ActualLiteralNamedNearGrid
import Falconer.ActualNamedFarCoarse

open Set Metric MeasureTheory Filter
open scoped ENNReal BigOperators
namespace Falconer
noncomputable section
open Classical
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {d N : ℕ}

def actualLiteralOccupiedFloorCodes (leaves : Finset (FrostmanCube.GridLeaf d N))
    (a b : ℕ) (parent : List (Fin d→Bool)) : Finset (Fin d→ℤ) :=
  (bCanonicalParentPrefixes leaves a b parent).image FrostmanCube.code

theorem actualLiteralOccupiedFloorCodes_card (leaves : Finset (FrostmanCube.GridLeaf d N))
    (a b : ℕ) (parent : List (Fin d→Bool)) :
    (actualLiteralOccupiedFloorCodes leaves a b parent).card≤(bCanonicalParentPrefixes leaves a b parent).card :=
  Finset.card_image_le

theorem actualLiteralOccupiedFloorCodes_cover
    (basis : OrthonormalBasis (Fin d) ℝ E) (o : E) (C : FrostmanCube d)
    (leaves : Finset (FrostmanCube.GridLeaf d N)) (a b : ℕ) (hab : a≤b) (hb : b≤N)
    (P : List (Fin d→Bool)) (hP : P.length=a) (x : E)
    (hx : x∈SuffixParent basis o C P) (hclass : x∈literalCanonicalClassSupport basis o C leaves) :
    nearShellAddress basis (suffixCanonicalFloorOrigin basis o C) (C.side/(2:ℝ)^b) x∈
      actualLiteralOccupiedFloorCodes leaves a b P := by
  obtain ⟨l,hl⟩ := bCanonicalParent_covers_original basis o C leaves a b hab hb P hP hclass hx
  have H := (suffixCanonicalFloor_address_iff basis o C l.val b
    (bCanonicalParent_length leaves a b hb P l) x).mpr hl
  rw [H]
  exact Finset.mem_image.mpr ⟨l.val,l.property,rfl⟩

/-- Almost-everywhere coverage of the *original* parent measure by
its genuine occupied floor codes. This preserves the regular class
count and never promotes it to coverage of geometric empty cells. -/
theorem actualLiteralOccupiedFloorCodes_restrict
    (basis : OrthonormalBasis (Fin d) ℝ E) (o : E) (C : FrostmanCube d)
    (leaves : Finset (FrostmanCube.GridLeaf d N)) (a b : ℕ) (hab : a≤b) (hb : b≤N)
    (P : List (Fin d→Bool)) (hP : P.length=a) (μ : Measure E)
    (hclass : ∀ᵐ x ∂μ,x∈literalCanonicalClassSupport basis o C leaves) :
    let X := SuffixParent basis o C P
    let o' := suffixCanonicalFloorOrigin basis o C
    let h := C.side/(2:ℝ)^b
    let s := actualLiteralOccupiedFloorCodes leaves a b P
    μ.restrict X=μ.restrict (⋃ z∈s,nearShellCell basis o' h X z) := by
  dsimp only
  apply Measure.restrict_congr_set
  filter_upwards [hclass] with x hx
  change (x∈SuffixParent basis o C P)=(x∈⋃ z∈actualLiteralOccupiedFloorCodes leaves a b P,
    nearShellCell basis (suffixCanonicalFloorOrigin basis o C) (C.side/(2:ℝ)^b) (SuffixParent basis o C P) z)
  apply propext
  constructor
  · intro hp
    exact mem_iUnion₂.mpr ⟨_,actualLiteralOccupiedFloorCodes_cover basis o C leaves a b hab hb P hP x hp hx,⟨hp,rfl⟩⟩
  · intro h
    obtain ⟨z,hz,hx'⟩ := mem_iUnion₂.mp h
    exact hx'.1

/-- Each original four-point class tuple in a genuine close band
has its actual occupied coarse rectangle. Since the original law
is class-supported, intersecting a band with the actual occupied
union changes no restricted measure at all. -/
theorem actualLiteralFarOccupiedUnion_restrict
    (basis : OrthonormalBasis (Fin d) ℝ E) (o : E) (C : FrostmanCube d)
    (leaves : Finset (FrostmanCube.GridLeaf d N)) (a b : ℕ) (hab : a≤b) (hb : b≤N)
    (P Q : List (Fin d→Bool)) (hP : P.length=a) (hQ : Q.length=a)
    (μ : Measure E) [IsFiniteMeasure μ]
    (hclass : ∀ᵐ x ∂μ,x∈literalCanonicalClassSupport basis o C leaves)
    (L : ℝ) (B : Set ((E×E)×(E×E)))
    (hB : B⊆((SuffixParent basis o C P×ˢSuffixParent basis o C P)×ˢ
      (SuffixParent basis o C Q×ˢSuffixParent basis o C Q))∩actualFarCoarseClose L (C.side/(2:ℝ)^b)) :
    let X := SuffixParent basis o C P
    let Y := SuffixParent basis o C Q
    let o' := suffixCanonicalFloorOrigin basis o C
    let h := C.side/(2:ℝ)^b
    let s₁ := actualLiteralOccupiedFloorCodes leaves a b P
    let s₂ := actualLiteralOccupiedFloorCodes leaves a b Q
    let K := actualNamedFarCoarseQuads basis o' o' h L X Y s₁ s₂
    let A := ⋃ z∈K,actualNamedFarFineRect basis o' o' h X Y z
    let ρ := (μ.prod μ).prod (μ.prod μ)
    ρ.restrict B=ρ.restrict (B∩A) := by
  dsimp only
  let X := SuffixParent basis o C P
  let Y := SuffixParent basis o C Q
  let o' := suffixCanonicalFloorOrigin basis o C
  let h := C.side/(2:ℝ)^b
  let s₁ := actualLiteralOccupiedFloorCodes leaves a b P
  let s₂ := actualLiteralOccupiedFloorCodes leaves a b Q
  let K := actualNamedFarCoarseQuads basis o' o' h L X Y s₁ s₂
  let A := ⋃ z∈K,actualNamedFarFineRect basis o' o' h X Y z
  let ρ := (μ.prod μ).prod (μ.prod μ)
  have hAE₁ := (Measure.quasiMeasurePreserving_fst (μ:=μ) (ν:=μ)).ae hclass
  have hAE₂ := (Measure.quasiMeasurePreserving_snd (μ:=μ) (ν:=μ)).ae hclass
  have hAE₁₁ := (Measure.quasiMeasurePreserving_fst (μ:=μ.prod μ) (ν:=μ.prod μ)).ae hAE₁
  have hAE₁₂ := (Measure.quasiMeasurePreserving_fst (μ:=μ.prod μ) (ν:=μ.prod μ)).ae hAE₂
  have hAE₂₁ := (Measure.quasiMeasurePreserving_snd (μ:=μ.prod μ) (ν:=μ.prod μ)).ae hAE₁
  have hAE₂₂ := (Measure.quasiMeasurePreserving_snd (μ:=μ.prod μ) (ν:=μ.prod μ)).ae hAE₂
  change ρ.restrict B=ρ.restrict (B∩A)
  apply Measure.restrict_congr_set
  filter_upwards [hAE₁₁,hAE₁₂,hAE₂₁,hAE₂₂] with p h₁ h₂ h₃ h₄
  change (p∈B)=(p∈B∩A)
  apply propext
  constructor
  · intro hp
    have H := hB hp
    let z : FarCoarseQuad d := ((nearShellAddress basis o' h p.1.1,nearShellAddress basis o' h p.2.1),
      (nearShellAddress basis o' h p.1.2,nearShellAddress basis o' h p.2.2))
    have hmem : p∈actualNamedFarFineRect basis o' o' h X Y z :=
      ⟨⟨⟨H.1.1.1,rfl⟩,⟨H.1.1.2,rfl⟩⟩,⟨⟨H.1.2.1,rfl⟩,⟨H.1.2.2,rfl⟩⟩⟩
    refine ⟨hp,mem_iUnion₂.mpr ⟨z,?_,hmem⟩⟩
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨?_,?_⟩,
      Finset.mem_product.mpr ⟨?_,?_⟩⟩,p,hmem,H.2⟩
    · exact actualLiteralOccupiedFloorCodes_cover basis o C leaves a b hab hb P hP p.1.1 H.1.1.1 h₁
    · exact actualLiteralOccupiedFloorCodes_cover basis o C leaves a b hab hb Q hQ p.2.1 H.1.2.1 h₃
    · exact actualLiteralOccupiedFloorCodes_cover basis o C leaves a b hab hb P hP p.1.2 H.1.1.2 h₂
    · exact actualLiteralOccupiedFloorCodes_cover basis o C leaves a b hab hb Q hQ p.2.2 H.1.2.2 h₄
  · exact And.left

end
end Falconer
