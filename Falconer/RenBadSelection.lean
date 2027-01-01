import Falconer.RenBadDirections
import Falconer.RenDirectionDraw

/-! Actual Borel choice of one successful finite grid tube list, not an
assumed measurable selector. It is independent of the angular law. -/
namespace Falconer
noncomputable section
open Set MeasureTheory
open scoped ENNReal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]

/-- Enumerate the allowed sublists of the grid with no duplication. -/
def renAllowedAnchors (G : Finset E) (m : ℕ) : Finset (Finset E) :=
  G.powerset.filter (fun A => A.card ≤ m)

def renAllowedList (G : Finset E) (m : ℕ) :
    Fin ((renAllowedAnchors G m).card) → Finset E :=
  fun i => ((Fintype.equivFin ↥(renAllowedAnchors G m)).symm
    (Fin.cast (Fintype.card_coe _).symm i)).val

theorem renAllowedList_mem (G : Finset E) (m : ℕ)
    (i : Fin ((renAllowedAnchors G m).card)) :
    renAllowedList G m i ⊆ G ∧ (renAllowedList G m i).card ≤ m := by
  have h : renAllowedList G m i ∈ renAllowedAnchors G m := by
    unfold renAllowedList
    exact Subtype.property _
  exact ⟨Finset.mem_powerset.mp (Finset.mem_filter.mp h).1,(Finset.mem_filter.mp h).2⟩

theorem renAllowedList_surj (G : Finset E) (m : ℕ) (A : Finset E)
    (hA : A ⊆ G) (hm : A.card ≤ m) :
    ∃ i, renAllowedList G m i = A := by
  classical
  have h : A ∈ renAllowedAnchors G m :=
    Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hA,hm⟩
  let i := Fin.cast (Fintype.card_coe _)
    ((Fintype.equivFin ↥(renAllowedAnchors G m)) ⟨A,h⟩)
  refine ⟨i,?_⟩
  unfold renAllowedList i
  simp

/-- A single Borel relation that at each bad direction selects one
successful rounded tube list and never captures mass outside it. -/
def renBadSelectedRelation (α : Measure E) (G : Finset E)
    (m : ℕ) (r : ℝ) (c : ℝ≥0∞) : Set (E × E) :=
    renSelectedRelation
      (fun i => {w | c ≤ α (renAnchorList w (renAllowedList G m i) r)})
      (fun i => {p | p.2 ∈ renAnchorList p.1 (renAllowedList G m i) r})

theorem renBadSelectedRelation_measurable (α : Measure E) [IsFiniteMeasure α]
    (G : Finset E) (m : ℕ) (r : ℝ) (c : ℝ≥0∞) :
    MeasurableSet (renBadSelectedRelation α G m r c) := by
  unfold renBadSelectedRelation
  exact renSelectedRelation_measurable _ _
    (fun i => measurableSet_le measurable_const (renAnchorList_mass_measurable α _ r))
    (fun i => renAnchorList_joint_measurable _ r)

/-- The union of successful enumerated choices is exactly the bad set. -/
theorem renBadDirections_enumerated (α : Measure E) (G : Finset E)
    (m : ℕ) (r : ℝ) (c : ℝ≥0∞) :
    renBadDirections α G m r c =
      ⋃ i : Fin ((renAllowedAnchors G m).card),
        {w | c ≤ α (renAnchorList w (renAllowedList G m i) r)} := by
  classical
  ext w
  simp only [renBadDirections,mem_iUnion,Finset.mem_filter,Finset.mem_powerset,mem_setOf_eq]
  constructor
  · rintro ⟨A,⟨hA,hm⟩,hcap⟩
    obtain ⟨i,hi⟩ := renAllowedList_surj G m A hA hm
    exact ⟨i,by simpa [hi] using hcap⟩
  · rintro ⟨i,hi⟩
    exact ⟨_,renAllowedList_mem G m i,hi⟩

theorem renBadSelectedRelation_actual_fibre (α : Measure E) (G : Finset E)
    (m : ℕ) (r : ℝ) (c : ℝ≥0∞) {w : E}
    (hw : w ∈ renBadDirections α G m r c) :
    ∃ A ⊆ G, A.card ≤ m ∧ c ≤ α (renAnchorList w A r) ∧
      (fun x : E => (w,x)) ⁻¹' renBadSelectedRelation α G m r c =
        renAnchorList w A r := by
  let S := fun i : Fin ((renAllowedAnchors G m).card) =>
    {w | c ≤ α (renAnchorList w (renAllowedList G m i) r)}
  have hc : w ∈ ⋃ i, renFirstCell S i := by
    rw [renFirstCell_cover]
    exact (renBadDirections_enumerated α G m r c) ▸ hw
  obtain ⟨i,hi⟩ := mem_iUnion.mp hc
  obtain ⟨hA,hm⟩ := renAllowedList_mem G m i
  refine ⟨renAllowedList G m i,hA,hm,hi.1,?_⟩
  unfold renBadSelectedRelation
  exact renSelectedRelation_fibre S _ hi

/-- Capture lower bound for the actual chosen relation under any
probability supported on the bad set (e.g. its normalized restriction). -/
theorem renBadSelectedRelation_mean (α : Measure E) [IsFiniteMeasure α]
    (β : Measure E) [IsProbabilityMeasure β] (G : Finset E)
    (m : ℕ) (r : ℝ) (c : ℝ≥0∞)
    (hβ : ∀ᵐ w ∂β, w ∈ renBadDirections α G m r c) :
    c ≤ ∫⁻ w, ∫⁻ x, renIncidence (renBadSelectedRelation α G m r c) (w,x) ∂α ∂β := by
  unfold renBadSelectedRelation
  apply ren_selected_capture_mean
  · exact fun _ => measurableSet_le measurable_const (renAnchorList_mass_measurable α _ r)
  · exact fun _ => renAnchorList_joint_measurable _ r
  · simpa only [← renBadDirections_enumerated] using hβ
  · intro i w hw
    exact hw

end
end Falconer
