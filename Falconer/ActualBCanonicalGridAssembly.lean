import Falconer.ActualBCanonicalLattice
import Falconer.ActualBCanonicalParentCard
import Falconer.ActualBPlateauAdapter
import Falconer.ActualSuffixCanonicalGrid

open Set MeasureTheory Metric Filter
open scoped ContDiff InnerProductSpace ENNReal BigOperators
namespace Falconer
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]
  {d : ℕ}

/-- A B child is the original class restriction of a true half-open
cube, in the normalized chart x ↦ a*x. -/
def bCanonicalCell {S : Set E} (b : OrthonormalBasis (Fin d) ℝ E) (o : E)
    (C : FrostmanCube d) (a : ℝ) (P : Set S) (path : List (Fin d→Bool)) : Set S :=
  {x∈P | a • (x:E)∈suffixPhysicalCube b o (C.descend path)}

theorem bCanonicalCell_measurable {S : Set E} (b : OrthonormalBasis (Fin d) ℝ E) (o : E)
    (C : FrostmanCube d) (a : ℝ) (P : Set S) (hP : MeasurableSet P) (path : List (Fin d→Bool)) :
    MeasurableSet (bCanonicalCell b o C a P path) := by
  exact hP.inter ((suffixPhysicalCube_measurable b o _).preimage
    (measurable_const.smul measurable_subtype_coe))

theorem bCanonicalCell_disjoint {S : Set E} {L : Type} (s : Finset L)
    (b : OrthonormalBasis (Fin d) ℝ E) (o : E) (C : FrostmanCube d) (a : ℝ) (P : Set S)
    (path : L→List (Fin d→Bool)) (p : ℕ) (hp : ∀ i,(path i).length=p)
    (hinj : Function.Injective path) :
    Set.PairwiseDisjoint (↑s) (fun i => bCanonicalCell b o C a P (path i)) := by
  intro i hi j hj hij
  change Disjoint (bCanonicalCell b o C a P (path i)) (bCanonicalCell b o C a P (path j))
  rw [Set.disjoint_left]
  intro x hx hy
  apply hij
  exact hinj (C.descend_eq_of_mem _ _ ((hp i).trans (hp j).symm) hx.2 hy.2)

theorem bCanonicalCell_cover {S : Set E} {L : Type} (s : Finset L)
    (b : OrthonormalBasis (Fin d) ℝ E) (o : E) (C : FrostmanCube d) (a : ℝ) (P : Set S)
    (path : L→List (Fin d→Bool))
    (hcover : ∀ x∈P, ∃ i∈s,a • (x:E)∈suffixPhysicalCube b o (C.descend (path i))) :
    P = ⋃ i∈s,bCanonicalCell b o C a P (path i) := by
  ext x
  constructor
  · intro hx
    obtain ⟨i,hi,hm⟩ := hcover x hx
    exact mem_iUnion₂.mpr ⟨i,hi,hx,hm⟩
  · intro hx
    obtain ⟨i,hi,hm⟩ := mem_iUnion₂.mp hx
    exact hm.1

/-- Construct the actual B grid with its original measures,
occupied dyadic labels, original center coordinates, exact
ancestor groups and identity auxiliary plateau mask. -/
theorem exists_actualB_canonical_grid [Nontrivial E]
    {S : Set E} {L : Type} [Fintype L] [DecidableEq L]
    (b : OrthonormalBasis (Fin d) ℝ E) (o : E) (C : FrostmanCube d)
    (a₀ g p : ℕ) (hag : a₀≤g) (hgp : g≤p)
    (path : L→List (Fin d→Bool)) (hp : ∀ i,(path i).length=p)
    (hinj : Function.Injective path) (parent : List (Fin d→Bool))
    (hparent : ∀ i,(path i).take a₀=parent)
    (Ψ : ℝ×(E×E)→ℝ) {a : ℝ} (ha : 0<a)
    (hpoint : ∀ i, a⁻¹ • suffixPhysicalCentre b o (C.descend (path i))∈S)
    (P : Set S) (hP : MeasurableSet P) (μ : Measure S)
    (F : FullAnchorTests L E) (n : ℕ) (w₀ : DirectionSphere E)
    (profile : L→E→S→ℂ)
    (β : E→ℝ) (capRadius spatialRadius width : ℝ) (threshold : ℕ)
    (hc : 0≤capRadius) (hr : 0≤spatialRadius)
    (hdiam : Real.sqrt d*((C.side/(2:ℝ)^p)*(2:ℝ)^(p-g))≤spatialRadius)
    (hgood : ∀ i, F.good (n+1) i =
      retainedPhysicalParallelGood Finset.univ Ψ a
        (fun i => a⁻¹ • suffixPhysicalCentre b o (C.descend (path i))) i spatialRadius width (threshold:ℝ≥0∞))
    (hcap : ∀ q : DirectionSphere E, 0<β q → dist q w₀≤capRadius)
    (hcert : ∀ i (q : DirectionSphere E), ∀ x∈bCanonicalCell b o C a P (path i),
      profile i q x≠0 → q∈F.good n i) :
    let cell := fun i => bCanonicalCell b o C a P (path i)
    let f := bCellRestrictedSymbol cell profile
    ∃ A : ActualRetainedMaskedGrid Ψ a S L S d,
      A.μ=(volume : Measure E).toSphere ∧
      (∀ i,A.ν i=μ.restrict (cell i)) ∧
      (∀ q,A.weight q=β q) ∧
      (∀ i q x,retainedMaskedSymbol A.F A.n A.capCenter A.symbol i q x=f i q x) ∧
      (∀ i,A.point i=a⁻¹ • suffixPhysicalCentre b o (C.descend (path i))) ∧
      A.spacing=C.side/(2:ℝ)^p ∧ A.parentLevel=p-g ∧
      A.parents.card≤2^(d*(g-a₀)) ∧
      A.width=width ∧ A.capRadius=capRadius ∧ A.spatialRadius=spatialRadius ∧ A.threshold=threshold ∧ A.capCenter=w₀ ∧
      (∀ i x, x∈cell i → ‖a • (x:E)-a • A.point i‖≤Real.sqrt d*(C.side/(2:ℝ)^p)) ∧
      (∀ i j, ‖a • A.point i-a • A.point j‖≤Real.sqrt d*(C.side/(2:ℝ)^a₀)) := by
  classical
  dsimp only
  let cell := fun i => bCanonicalCell b o C a P (path i)
  let point := fun i => a⁻¹ • suffixPhysicalCentre b o (C.descend (path i))
  let A : ActualRetainedMaskedGrid Ψ a S L S d := {
    basis := b
    origin := suffixCanonicalLatticeOrigin b o C p
    spacing := C.side/(2:ℝ)^p
    spacing_pos := div_pos C.pos (by positivity)
    point := point
    grid := fun i => FrostmanCube.code (path i)
    point_mem := hpoint
    physical_center := fun i => suffixCanonicalLattice_normalized_center b o C ha _ _ (hp i)
    physical_injective := by
      intro i j h
      apply hinj
      apply C.code_inj_at_depth _ _ ((hp i).trans (hp j).symm)
      apply retainedGridCenter_injective b (suffixCanonicalLatticeOrigin b o C p) (h:=C.side/(2:ℝ)^p) (div_pos C.pos (by positivity))
      rw [←suffixCanonicalLattice_normalized_center b o C ha _ _ (hp i),
        ←suffixCanonicalLattice_normalized_center b o C ha _ _ (hp j)]
      exact h
    parentLevel := p-g
    F := F
    n := n
    capCenter := w₀
    μ := (volume : Measure E).toSphere
    ν := fun i => μ.restrict (cell i)
    weight := fun q => β q
    symbol := fun i q x => bCellRestrictedSymbol cell profile i q x
    capRadius := capRadius
    spatialRadius := spatialRadius
    width := width
    threshold := threshold
    capRadius_nonneg := hc
    spatialRadius_nonneg := hr
    parent_diameter := hdiam
    exact_good := hgood
    cap_support := fun i => Filter.Eventually.of_forall (fun z => hcap z.1)
  }
  refine ⟨A,rfl,fun _=>rfl,fun _=>rfl,?_,fun _=>rfl,rfl,rfl,?_,rfl,rfl,rfl,rfl,rfl,?_,?_⟩
  · exact bCellRestrictedSymbol_retained_identity F n w₀ cell profile hcert
  · exact bCanonical_parent_card path a₀ g p hag hgp hp parent hparent
  · intro i x hx
    change ‖a • (x:E)-a • point i‖≤_
    rw [show a • point i=suffixPhysicalCentre b o (C.descend (path i)) by
      dsimp [point]; rw [smul_smul,mul_inv_cancel₀ ha.ne',one_smul]]
    rw [←dist_eq_norm]
    have H := suffixPhysicalCube_diam b o (C.descend (path i)) hx.2 (suffixPhysicalCentre_mem b o _)
    rwa [C.descend_side,hp i] at H
  · intro i j
    change ‖a • point i-a • point j‖≤_
    simp only [point,smul_smul,mul_inv_cancel₀ ha.ne',one_smul]
    have hmem (i : L) : suffixPhysicalCentre b o (C.descend (path i))∈
      suffixPhysicalCube b o (C.descend parent) := by
      have H := C.descend_take_subset (path i) a₀ (suffixPhysicalCentre_mem b o (C.descend (path i)))
      rwa [hparent i] at H
    have hlen : parent.length=a₀ := by rw [←hparent i,List.length_take,hp i,min_eq_left (hag.trans hgp)]
    rw [←dist_eq_norm]
    have H := suffixPhysicalCube_diam b o (C.descend parent) (hmem i) (hmem j)
    rwa [C.descend_side,hlen] at H

end
end Falconer
