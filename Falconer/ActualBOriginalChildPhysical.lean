import Falconer.ActualBOriginalChildTransport
import Falconer.ActualShellAtoGraph
open Set MeasureTheory Metric Filter
namespace Falconer
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]
  {d : ℕ}
/-- Exact pullback of the B canonical child to the original
parent coordinates. In particular for the physical source
coordinates this is the original class restriction to the actual
half-open child, with no new spatial localization. -/
theorem shellGraphOriginalChild_canonical_eq {S : Set E}
    (F : E≃ᵐ E) (X : Set E) (hXS : ∀ x∈X,F x∈S)
    (b : OrthonormalBasis (Fin d) ℝ E) (o : E) (cube : FrostmanCube d)
    (e : ℝ) (path : List (Fin d→Bool)) :
    shellGraphOriginalChild S F X
      (bCanonicalCell b o cube e (shellGraphNormalizedParent S F X) path) =
      X∩{x | e • F x∈suffixPhysicalCube b o (cube.descend path)} := by
  ext x
  constructor
  · rintro ⟨hx,⟨z,hz,hzx⟩⟩
    exact ⟨hx,by change e • F x∈suffixPhysicalCube b o (cube.descend path); rw [←hzx]; exact hz.2⟩
  · rintro ⟨hx,hchild⟩
    refine ⟨hx,⟨⟨F x,hXS x hx⟩,⟨?_,hchild⟩,rfl⟩⟩
    change F.symm (F x)∈X
    simpa
/-- For the actual chart scaling of an original physical state the
same child is literally the original physical dyadic cube restriction. -/
theorem shellGraphOriginalChild_physical_eq {S : Set E}
    (F : E≃ᵐ E) (X : Set E) (hXS : ∀ x∈X,F x∈S)
    (b : OrthonormalBasis (Fin d) ℝ E) (o : E) (cube : FrostmanCube d)
    (e : ℝ) (hF : ∀ x,e • F x=x) (path : List (Fin d→Bool)) :
    shellGraphOriginalChild S F X
      (bCanonicalCell b o cube e (shellGraphNormalizedParent S F X) path) =
      X∩suffixPhysicalCube b o (cube.descend path) := by
  rw [shellGraphOriginalChild_canonical_eq F X hXS b o cube e path]
  simp only [hF,setOf_mem_eq]
/-- The true original child can also use the model-normalized
A coordinate transform with the exact physical cell map. -/
theorem shellGraphOriginalChild_A_left_eq {S : Set E}
    (p : ℝ×ℝ×E×E) (hp : p.2.1≠0)
    (X : Set E) (hXS : ∀ x∈X,shellGraphLeftCoord p hp x∈S)
    (b : OrthonormalBasis (Fin d) ℝ E) (o : E) (cube : FrostmanCube d)
    (path : List (Fin d→Bool)) :
    shellGraphOriginalChild S (shellGraphLeftCoord p hp) X
      (bCanonicalCell b o cube p.1 (shellGraphNormalizedParent S (shellGraphLeftCoord p hp) X) path) =
      X∩{x | p.1 • (p.2.2.1+p.2.1 • x)∈suffixPhysicalCube b o (cube.descend path)} := by
  rw [shellGraphOriginalChild_canonical_eq (shellGraphLeftCoord p hp) X hXS b o cube p.1 path]
  simp only [shellGraphLeftCoord_apply]

theorem shellGraphOriginalChild_A_right_eq {S : Set E}
    (p : ℝ×ℝ×E×E) (hp : p.2.1≠0)
    (X : Set E) (hXS : ∀ x∈X,shellGraphRightCoord p hp x∈S)
    (b : OrthonormalBasis (Fin d) ℝ E) (o : E) (cube : FrostmanCube d)
    (path : List (Fin d→Bool)) :
    shellGraphOriginalChild S (shellGraphRightCoord p hp) X
      (bCanonicalCell b o cube p.1 (shellGraphNormalizedParent S (shellGraphRightCoord p hp) X) path) =
      X∩{x | p.1 • (p.2.2.1+p.2.1 • (p.2.2.2+x))∈suffixPhysicalCube b o (cube.descend path)} := by
  rw [shellGraphOriginalChild_canonical_eq (shellGraphRightCoord p hp) X hXS b o cube p.1 path]
  simp only [shellGraphRightCoord_apply]
end
end Falconer
