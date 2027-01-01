import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.Tactic

/-! A measurable bad-direction superset constructed using only a fixed
finite anchor grid. Every continuum tube list is rounded into the grid
with no increase in its cardinality. -/
namespace Falconer
noncomputable section
open Set MeasureTheory
open scoped RealInnerProductSpace ENNReal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]

/-- Euclidean perpendicular residual; the direction must have norm ≤ 1
for the uniform anchor stability estimate. -/
def renPerpendicular (w z : E) : E := z - ⟪z,w⟫ • w

theorem renPerpendicular_sub (w z z' : E) :
    renPerpendicular w z - renPerpendicular w z' = renPerpendicular w (z-z') := by
  unfold renPerpendicular
  rw [inner_sub_left,sub_smul]
  abel

theorem renPerpendicular_norm (w z : E) (hw : ‖w‖ ≤ 1) :
    ‖renPerpendicular w z‖ ≤ 2*‖z‖ := by
  have hi : |⟪z,w⟫| ≤ ‖z‖*‖w‖ := abs_real_inner_le_norm _ _
  have hj : |⟪z,w⟫| ≤ ‖z‖ := hi.trans (by nlinarith [norm_nonneg z, norm_nonneg w])
  have hm : ‖⟪z,w⟫ • w‖ ≤ ‖z‖ := by
    rw [norm_smul, Real.norm_eq_abs]
    nlinarith [mul_nonneg (abs_nonneg ⟪z,w⟫) (sub_nonneg.mpr hw)]
  unfold renPerpendicular
  linarith [norm_sub_le z (⟪z,w⟫ • w)]

def renAnchorTube (w a : E) (r : ℝ) : Set E :=
    {x | ‖renPerpendicular w (x-a)‖ ≤ r}

def renAnchorList (w : E) (A : Finset E) (r : ℝ) : Set E :=
    ⋃ a ∈ A, renAnchorTube w a r

theorem renAnchorTube_round {w a a' : E} {r e : ℝ}
    (hw : ‖w‖ ≤ 1) (ha : ‖a-a'‖ ≤ e) :
    renAnchorTube w a r ⊆ renAnchorTube w a' (r+2*e) := by
  intro x hx
  change ‖renPerpendicular w (x-a)‖ ≤ r at hx
  change ‖renPerpendicular w (x-a')‖ ≤ r+2*e
  have he : ‖renPerpendicular w (x-a') - renPerpendicular w (x-a)‖ ≤ 2*e := by
    rw [renPerpendicular_sub,show (x-a')-(x-a)=a-a' by abel]
    linarith [renPerpendicular_norm w (a-a') hw]
  have htri := norm_add_le (renPerpendicular w (x-a') - renPerpendicular w (x-a))
    (renPerpendicular w (x-a))
  rw [sub_add_cancel] at htri
  linarith

theorem renAnchorList_round (A G : Finset E) (w : E) {r e : ℝ}
    (hw : ‖w‖ ≤ 1) (hgrid : ∀ a ∈ A, ∃ a' ∈ G, ‖a-a'‖ ≤ e) :
    ∃ B ⊆ G, B.card ≤ A.card ∧
      renAnchorList w A r ⊆ renAnchorList w B (r+2*e) := by
  classical
  let f : E → E := fun a => if h : a ∈ A then Classical.choose (hgrid a h) else 0
  have hf (a : E) (ha : a ∈ A) :
      f a ∈ G ∧ ‖a-f a‖ ≤ e := by
    simp only [f,dif_pos ha]
    exact Classical.choose_spec (hgrid a ha)
  refine ⟨A.image f,?_,Finset.card_image_le,?_⟩
  · intro y hy
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hy
    exact (hf a ha).1
  · intro x hx
    simp only [renAnchorList,mem_iUnion] at hx ⊢
    obtain ⟨a,ha,hx⟩ := hx
    exact ⟨f a,Finset.mem_image.mpr ⟨a,ha,rfl⟩,
      renAnchorTube_round hw (hf a ha).2 hx⟩

/-- Joint Borel tube membership in (direction, point). -/
theorem renAnchorTube_joint_measurable (a : E) (r : ℝ) :
    MeasurableSet {p : E × E | p.2 ∈ renAnchorTube p.1 a r} := by
  have h : Continuous (fun p : E × E => ‖renPerpendicular p.1 (p.2-a)‖) := by
    unfold renPerpendicular
    fun_prop
  exact measurableSet_le h.measurable measurable_const

theorem renAnchorList_joint_measurable (A : Finset E) (r : ℝ) :
    MeasurableSet {p : E × E | p.2 ∈ renAnchorList p.1 A r} := by
  have he : {p : E × E | p.2 ∈ renAnchorList p.1 A r} =
      ⋃ a ∈ A, {p : E × E | p.2 ∈ renAnchorTube p.1 a r} := by
    ext p; simp [renAnchorList]
  rw [he]
  exact A.measurableSet_biUnion (fun a _ => renAnchorTube_joint_measurable a r)

theorem renAnchorList_mass_measurable (α : Measure E) [IsFiniteMeasure α]
    (A : Finset E) (r : ℝ) : Measurable (fun w => α (renAnchorList w A r)) := by
  have h := (renAnchorList_joint_measurable A r)
  have hh : Measurable (fun w => α ((fun x : E => (w,x)) ⁻¹'
      {p : E × E | p.2 ∈ renAnchorList p.1 A r})) :=
    measurable_measure_prodMk_left h
  exact hh

/-- Independent of the angular law, since only the original point law
and the fixed finite grid enter this bad set. -/
def renBadDirections (α : Measure E) (G : Finset E)
    (m : ℕ) (r : ℝ) (c : ℝ≥0∞) : Set E :=
    ⋃ A ∈ G.powerset.filter (fun A => A.card ≤ m),
      {w | c ≤ α (renAnchorList w A r)}

set_option maxHeartbeats 2000000 in
theorem renBadDirections_measurable (α : Measure E) [IsFiniteMeasure α]
    (G : Finset E) (m : ℕ) (r : ℝ) (c : ℝ≥0∞) :
    MeasurableSet (renBadDirections α G m r c) := by
  classical
  unfold renBadDirections
  refine Finset.measurableSet_biUnion (f := fun A : Finset E => {w : E | c ≤ α (renAnchorList w A r)}) (G.powerset.filter (fun A => A.card ≤ m)) ?_
  intro A hA
  exact measurableSet_le measurable_const (renAnchorList_mass_measurable α A r)

theorem renBadDirections_round_cover (α : Measure E)
    (A G : Finset E) (w : E) {r e : ℝ} {m : ℕ} {c : ℝ≥0∞}
    (hw : ‖w‖ ≤ 1) (hgrid : ∀ a ∈ A, ∃ a' ∈ G, ‖a-a'‖ ≤ e)
    (hcard : A.card ≤ m) (hmass : c ≤ α (renAnchorList w A r)) :
    w ∈ renBadDirections α G m (r+2*e) c := by
  classical
  obtain ⟨B,hB,hBc,hsub⟩ := renAnchorList_round A G w hw hgrid
  simp only [renBadDirections,mem_iUnion,Finset.mem_filter,Finset.mem_powerset,mem_setOf_eq]
  exact ⟨B,⟨hB,hBc.trans hcard⟩,hmass.trans (measure_mono hsub)⟩

/-- Outside this one measurable set, every successful original tube list
with anchors covered by the grid is excluded. -/
theorem renBadDirections_outside (α : Measure E)
    (A G : Finset E) (w : E) {r e : ℝ} {m : ℕ} {c : ℝ≥0∞}
    (hw : ‖w‖ ≤ 1) (hgrid : ∀ a ∈ A, ∃ a' ∈ G, ‖a-a'‖ ≤ e)
    (hcard : A.card ≤ m) (hout : w ∉ renBadDirections α G m (r+2*e) c) :
    α (renAnchorList w A r) < c :=
  lt_of_not_ge (fun h => hout (renBadDirections_round_cover α A G w hw hgrid hcard h))

end
end Falconer
