import Falconer.ActualNamedDOriginalLaw

open Set MeasureTheory
open scoped ENNReal
namespace Falconer
noncomputable section
open TranslatedBinCollision
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Exact named original distance collision normalization on the
original ambient class product law. This is the quantity paid by
the far and low transitions, not a re-normalized conditional law. -/
theorem suffixNamedD_ambient_collision
    {d N : ℕ} (A : ℕ→ℝ) (q a t i : ℕ)
    (b : OrthonormalBasis (Fin d) ℝ E) (o : E) (C : FrostmanCube d) (P Q : List (Fin d→Bool))
    (F : FullAnchorTests (SuffixAnchorIndex d) E)
    (w : SuffixParent b o C P × SuffixParent b o C Q → DirectionSphere E)
    (D : E×E→ℝ) (hD : Measurable D) (ρ : Measure E) [IsFiniteMeasure ρ]
    (Cf M : ℝ) (hM : 0<M)
    (hG : MeasurableSet (actualSuffixTestRelation A q a t i F (suffixParentLeaf b o C P N)
      (suffixParentLeaf b o C Q N) w)) :
    let G := actualSuffixTestRelation A q a t i F (suffixParentLeaf b o C P N)
      (suffixParentLeaf b o C Q N) w
    let f := Prod.map ((↑):SuffixParent b o C P→E) ((↑):SuffixParent b o C Q→E)
    let law := ((ρ.prod ρ).restrict (f '' G)).map D
    ((law.prod law) (collision ((2:ℝ)^(-(t:ℝ))) Cf 0)).toReal =
      M^4*((2:ℝ)^(t-a))⁻¹*suffixNamedD (N:=N) A q a t i b o C P Q F w D ρ Cf M := by
  dsimp only
  have hEq := suffix_namedD_law_ambient ρ (SuffixParent b o C P) (SuffixParent b o C Q)
    (suffixPhysicalCube_measurable b o _) (suffixPhysicalCube_measurable b o _) _ hG D hD
  dsimp only at hEq
  rw [← hEq]
  unfold suffixNamedD
  dsimp only
  have h1 : (M^4:ℝ)≠0 := by positivity
  have h2 : (2:ℝ)^(t-a)≠0 := by positivity
  field_simp
  <;> ring

/-- The named state is nonnegative with no positive mass assumption. -/
theorem suffixNamedD_nonneg {d N : ℕ} (A : ℕ→ℝ) (q a t i : ℕ)
    (b : OrthonormalBasis (Fin d) ℝ E) (o : E) (C : FrostmanCube d) (P Q : List (Fin d→Bool))
    (F : FullAnchorTests (SuffixAnchorIndex d) E)
    (w : SuffixParent b o C P × SuffixParent b o C Q → DirectionSphere E)
    (D : E×E→ℝ) (ρ : Measure E) (Cf M : ℝ) :
    0≤suffixNamedD (N:=N) A q a t i b o C P Q F w D ρ Cf M := by
  unfold suffixNamedD
  positivity

end
end Falconer
