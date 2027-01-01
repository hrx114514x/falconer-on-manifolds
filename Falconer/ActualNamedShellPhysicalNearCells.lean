import Falconer.ActualNamedShellGraphChild
import Falconer.ActualNearShellCells
open Set MeasureTheory
open scoped ENNReal
namespace Falconer
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]
/-- Subtype region in the normalized graph domain corresponding to
the original physical set, with no change of membership at a boundary. -/
def shellGraphPhysicalRegion (S : Set E) (F : E≃ᵐ E) (X : Set E) : Set S :=
  (fun x : S => F.symm x) ⁻¹' X
theorem shellGraphPhysicalRegion_measurable (S : Set E) (F : E≃ᵐ E) {X : Set E}
    (hX : MeasurableSet X) : MeasurableSet (shellGraphPhysicalRegion S F X) :=
  (F.symm.measurable.comp measurable_subtype_coe) hX
/-- Restrict the transported original parent measure to one original
physical subcell; this is exactly the measure obtained by restricting
to that subcell before transporting. -/
theorem shellGraphCellMeasure_restrict_physical (S : Set E) (hS : MeasurableSet S)
    (F : E≃ᵐ E) (μ : Measure E) (X Y : Set E) (hY : MeasurableSet Y) (hYX : Y⊆X) :
    (shellGraphCellMeasure S F μ X).restrict (shellGraphPhysicalRegion S F Y) =
      shellGraphCellMeasure S F μ Y := by
  unfold shellGraphCellMeasure shellGraphPhysicalRegion
  have hs : (fun x : S => F.symm x) ⁻¹' Y = (Subtype.val : S→E) ⁻¹' (F.symm ⁻¹' Y) := rfl
  rw [hs,← (MeasurableEmbedding.subtype_coe hS).comap_restrict,
    F.restrict_map,Measure.restrict_restrict (F.measurable (F.symm.measurable hY))]
  have hpre : F ⁻¹' (F.symm ⁻¹' Y)=Y := by ext x; simp
  rw [hpre,inter_eq_left.mpr hYX]
/-- Actual half-open original regions partition the transported graph
domain's parent region. The regions are pulled back using the same F
which already defines the original graph child measures. -/
theorem shellGraphPhysicalRegion_near_partition {d : ℕ}
    (b : OrthonormalBasis (Fin d) ℝ E) (o : E) {h : ℝ} (hh : 0 < h)
    (S : Set E) (F : E≃ᵐ E) (X : Set E) (hX : MeasurableSet X)
    (s : Finset (Fin d→ℤ)) (hs : ∀ x∈X, nearShellAddress b o h x∈s) :
    let A := fun i => shellGraphPhysicalRegion S F (nearShellCell b o h X i)
    shellGraphPhysicalRegion S F X = ⋃ i∈s,A i ∧
      (∀ i∈s,MeasurableSet (A i)) ∧ Set.PairwiseDisjoint (↑s) A := by
  dsimp only
  refine ⟨?_,fun i _ => shellGraphPhysicalRegion_measurable S F (nearShellCell_measurable b o hh hX i),?_⟩
  · unfold shellGraphPhysicalRegion
    nth_rw 1 [nearShellCell_cover b o h X s hs]
    ext x
    simp
  · intro i hi j hj hij
    exact (nearShellCell_pairwiseDisjoint b o h X s hi hj hij).preimage _
/-- The physical grid subcell restriction has the exact normalized
child measure required in the actual graph state. -/
theorem shellGraphCellMeasure_restrict_nearCell {d : ℕ}
    (b : OrthonormalBasis (Fin d) ℝ E) (o : E) {h : ℝ} (hh : 0 < h)
    (S : Set E) (hS : MeasurableSet S) (F : E≃ᵐ E) (μ : Measure E)
    (X : Set E) (hX : MeasurableSet X) (i : Fin d→ℤ) :
    (shellGraphCellMeasure S F μ X).restrict (shellGraphPhysicalRegion S F (nearShellCell b o h X i)) =
      shellGraphCellMeasure S F μ (nearShellCell b o h X i) :=
  shellGraphCellMeasure_restrict_physical S hS F μ X _ (nearShellCell_measurable b o hh hX i) inter_subset_left
end
end Falconer
