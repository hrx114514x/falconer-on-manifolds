import Falconer.ActualSuffixCanonicalGrid
import Falconer.ActualSuffixProjectionTest

open Set MeasureTheory
open scoped ENNReal
namespace Falconer
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {d N : ℕ}

/-- Full original conditioned projection count at an anchor contained
in the current parent is unaffected by parent restriction. -/
theorem suffix_full_conditional_parent_exact
    (ρ : Measure E) [IsFiniteMeasure ρ] (P Y : Set E)
    (hP : MeasurableSet P) (hY : MeasurableSet Y) (hsub : Y⊆P)
    (B : E→L[ℝ] ℝ) (W : ℝ) :
    ((ρ.restrict P).prod (ρ.restrict P)) {xy∈Y×ˢY | |B (xy.1-xy.2)|≤W} =
      (ρ.prod ρ) {xy∈Y×ˢY | |B (xy.1-xy.2)|≤W} := by
  let S := {xy : E×E | xy∈Y×ˢY ∧ |B (xy.1-xy.2)|≤W}
  have hS : MeasurableSet S := (hY.prod hY).inter
    ((B.continuous.measurable.comp (measurable_fst.sub measurable_snd)).abs measurableSet_Iic)
  change ((ρ.restrict P).prod (ρ.restrict P)) S = (ρ.prod ρ) S
  rw [Measure.prod_restrict,Measure.restrict_apply hS,Set.inter_eq_left.mpr]
  intro xy hxy
  exact ⟨hsub hxy.1.1,hsub hxy.1.2⟩

/-- The actual depth-p source cell inside a full parent subtype has
image precisely its original anchor cube, not merely a smaller subset. -/
theorem suffix_parent_fibre_image
    (b : OrthonormalBasis (Fin d) ℝ E) (o : E) (C : FrostmanCube d)
    (P : Set E) (p : ℕ) (hpN : p≤N)
    (leaf : P→FrostmanCube.GridLeaf d N)
    (hleaf : ∀ y, (y:E)∈suffixPhysicalCube b o (C.descend (leaf y).val))
    (z : SuffixDepthPrefix d N p)
    (hsub : suffixPhysicalCube b o (C.descend z.val)⊆P) :
    ((↑):P→E) '' {y | suffixDepthPrefix (p:=p) (leaf y)=z} =
      suffixPhysicalCube b o (C.descend z.val) := by
  rw [suffixDepthPrefix_fibre b o C ((↑):P→E) leaf hleaf p hpN z]
  ext y
  constructor
  · rintro ⟨y,hy,rfl⟩; exact hy
  · intro hy
    exact ⟨⟨y,hsub hy⟩,hy,rfl⟩

/-- An original full projection-test count at the canonical physical
anchor pays exactly the current full parent source law. -/
theorem suffix_parent_projection_cost
    (ρ : Measure E) [IsFiniteMeasure ρ] (P Y : Set E)
    (hP : MeasurableSet P) (hY : MeasurableSet Y) (hsub : Y⊆P)
    (B : E→L[ℝ] ℝ) (W Q : ℝ)
    (hgood : (ρ.prod ρ) {xy∈Y×ˢY | |B (xy.1-xy.2)|≤W} ≤
      ENNReal.ofReal (Q*(ρ Y).toReal^2)) :
    let ν := ρ.comap ((↑):P→E)
    let ν' := ν.map ((↑):P→E)
    (ν'.prod ν') {xy∈Y×ˢY | |B (xy.1-xy.2)|≤W} ≤
      ENNReal.ofReal (Q*(ν' Y).toReal^2) := by
  dsimp only
  rw [map_comap_subtype_coe hP, suffix_full_conditional_parent_exact ρ P Y hP hY hsub,
    Measure.restrict_apply hY,Set.inter_eq_left.mpr hsub]
  exact hgood
end
end Falconer
