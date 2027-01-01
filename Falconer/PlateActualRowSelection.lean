import Falconer.PlateGreedyRows
import Falconer.FrostmanGridLevel
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.Topology.MetricSpace.Lipschitz

/-! Execute the finite row algorithm on actual original masses of half-open
coordinate cells. A band certificate hits exactly the cells meeting its
band. Whole removed cells lie in the enlarged band under a quantitative
Lipschitz premise. No geodesic estimate is assumed to have been proved. -/
namespace Falconer
namespace FrostmanCube
open Set MeasureTheory
open scoped ENNReal NNReal BigOperators
noncomputable section
variable {d : ℕ} {P X : Type*}
abbrev RowCell (d : ℕ) := List (Fin d → Bool)

def plateRowCarrier (C : FrostmanCube d) (S : Finset (RowCell d)) :
    Set (Fin d → ℝ) := ⋃ q ∈ S, (C.descend q).carrier

private theorem plate_carrier_measurable (C : FrostmanCube d) : MeasurableSet C.carrier := by
  have h : C.carrier = ⋂ i : Fin d, (fun x : Fin d → ℝ => x i) ⁻¹' Ico (C.origin i) (C.origin i + C.side) := by
    ext x
    simp [carrier]
  rw [h]
  exact MeasurableSet.iInter fun i => (measurable_pi_apply i) measurableSet_Ico

theorem plateRowCarrier_measurable (C : FrostmanCube d) (S : Finset (RowCell d)) :
    MeasurableSet (C.plateRowCarrier S) :=
  S.measurableSet_biUnion fun q _ => plate_carrier_measurable (C.descend q)

theorem plateRowCarrier_disjoint_cells (C : FrostmanCube d) (n : ℕ)
    (S : Finset (RowCell d)) (hdepth : ∀ q ∈ S, q.length = n) :
    (↑S : Set (RowCell d)).PairwiseDisjoint (fun q => (C.descend q).carrier) := by
  intro a ha b hb hab
  change Disjoint (C.descend a).carrier (C.descend b).carrier
  rw [Set.disjoint_left]
  intro x hxa hxb
  exact hab (C.descend_eq_of_mem a b ((hdepth a ha).trans (hdepth b hb).symm) hxa hxb)

def plateCellWeight (C : FrostmanCube d) (μ : Measure (Fin d → ℝ)) (q : RowCell d) :
    ℝ := (μ (C.descend q).carrier).toReal

theorem plateRowCarrier_mass (C : FrostmanCube d) (μ : Measure (Fin d → ℝ)) [IsFiniteMeasure μ]
    (n : ℕ) (S : Finset (RowCell d)) (hdepth : ∀ q ∈ S, q.length = n) :
    (μ (C.plateRowCarrier S)).toReal = plateRowMass (C.plateCellWeight μ) S := by
  rw [plateRowCarrier,plateRowMass,measure_biUnion_finset (C.plateRowCarrier_disjoint_cells n S hdepth)
    (fun q _ => plate_carrier_measurable (C.descend q)), ENNReal.toReal_sum]
  · rfl
  · intro q _
    exact measure_ne_top _ _

theorem plateRowCarrier_mono (C : FrostmanCube d) {S T : Finset (RowCell d)} (h : S ⊆ T) :
    C.plateRowCarrier S ⊆ C.plateRowCarrier T := by
  intro y hy
  obtain ⟨q,hq,hyq⟩ := mem_iUnion₂.mp hy
  exact mem_iUnion₂.mpr ⟨q,h hq,hyq⟩

/-- The representative band defines actual finite patterns, even when all
possible plane certificates form an uncountable family. -/
def plateHitPattern (C : FrostmanCube d) (n : ℕ) (band : P → Set (Fin d → ℝ)) (p : P) :
    Finset (RowCell d) := by
  classical
  exact (frontier n []).filter fun q => ((C.descend q).carrier ∩ band p).Nonempty

theorem plateHitPattern_cover (C : FrostmanCube d) (n : ℕ) (band : P → Set (Fin d → ℝ))
    (S : Finset (RowCell d)) (hS : S ⊆ frontier n []) (p : P) :
    C.plateRowCarrier S ∩ band p ⊆ C.plateRowCarrier (S ∩ C.plateHitPattern n band p) := by
  classical
  intro y hy
  obtain ⟨q,hq,hyq⟩ := mem_iUnion₂.mp hy.1
  refine mem_iUnion₂.mpr ⟨q,Finset.mem_inter.mpr ⟨hq,?_⟩,hyq⟩
  exact Finset.mem_filter.mpr ⟨hS hq,⟨y,hyq,hy.2⟩⟩

theorem plateFrontier_length (n : ℕ) {q : RowCell d} (hq : q ∈ frontier n []) :
    q.length = n := by
  obtain ⟨t,ht,rfl⟩ := (frontier_spec n).mp hq
  simpa using ht

/-- The exact cell width controls all points of a selected hit cell, by
comparison with one arbitrary actual band witness in that cell. -/
theorem plateHitPattern_enlarged (C : FrostmanCube d) (n : ℕ)
    (g : P → (Fin d → ℝ) → ℝ) (K : ℝ≥0) (hg : ∀ p, LipschitzWith K (g p))
    (R : ℝ) (p : P) (q : RowCell d) (hq : q ∈ C.plateHitPattern n (fun p => {y | g p y ≤ R}) p) :
    ∀ y ∈ (C.descend q).carrier, g p y ≤ R + (K:ℝ)*(C.side / 2^n) := by
  classical
  obtain ⟨hq, v, hvq, hv⟩ := Finset.mem_filter.mp hq
  intro y hy
  have hdist := (C.descend q).dist_le_side hy hvq
  rw [descend_side, plateFrontier_length n hq] at hdist
  have hb := (hg p).dist_le_mul y v
  rw [Real.dist_eq] at hb
  have hd : g p y - g p v ≤ (K:ℝ)*(C.side/2^n) :=
    (le_abs_self _).trans (hb.trans (mul_le_mul_of_nonneg_left hdist K.coe_nonneg))
  change g p v ≤ R at hv
  linarith

/-- Distinct finite cell sets at the same depth give genuinely disjoint
physical point sets, with no boundary overlap. -/
theorem plateRowCarrier_disjoint (C : FrostmanCube d) (n : ℕ)
    {S T : Finset (RowCell d)}
    (hS : ∀ q ∈ S, q.length = n) (hT : ∀ q ∈ T, q.length = n)
    (hST : Disjoint S T) : Disjoint (C.plateRowCarrier S) (C.plateRowCarrier T) := by
  rw [Set.disjoint_left]
  intro y hy hz
  obtain ⟨q,hq,hyq⟩ := mem_iUnion₂.mp hy
  obtain ⟨r,hr,hyr⟩ := mem_iUnion₂.mp hz
  have he := C.descend_eq_of_mem q r ((hS q hq).trans (hT r hr).symm) hyq hyr
  exact (Finset.disjoint_left.mp hST) hq (he.symm ▸ hr)

/-- The event labels partition actual removed points. -/
theorem plateTrace_physical_partition (C : FrostmanCube d) (w : RowCell d → ℝ)
    (pattern : P → Finset (RowCell d)) (τ : ℝ)
    {S U : Finset (RowCell d)} {ev : List (P × Finset (RowCell d))}
    (h : PlateRowTrace w pattern τ S ev U) :
    C.plateRowCarrier S = C.plateRowCarrier U ∪ ⋃ e ∈ ev, C.plateRowCarrier e.2 := by
  ext y
  constructor
  · intro hy
    obtain ⟨q,hq,hyq⟩ := mem_iUnion₂.mp hy
    rcases (h.membership_partition q).mp hq with hqU | ⟨e,he,hqe⟩
    · exact Or.inl (mem_iUnion₂.mpr ⟨q,hqU,hyq⟩)
    · exact Or.inr (mem_iUnion₂.mpr ⟨e,he,mem_iUnion₂.mpr ⟨q,hqe,hyq⟩⟩)
  · rintro (hy | hy)
    · exact C.plateRowCarrier_mono h.final_subset hy
    · obtain ⟨e,he,hy⟩ := mem_iUnion₂.mp hy
      exact C.plateRowCarrier_mono (h.event_subset e he).1 hy

/-- A probability law's actual finite row yields disjoint labelled whole
cell deletions and the last relation has true band mass at most τ. -/
theorem plateActualRowSelection (C : FrostmanCube d) (μ : Measure (Fin d → ℝ))
    [IsProbabilityMeasure μ] (n : ℕ) (S : Finset (RowCell d)) (hS : S ⊆ frontier n [])
    (band : P → Set (Fin d → ℝ)) (τ : ℝ) (hτ : 0 < τ) :
    ∃ ev U, PlateRowTrace (C.plateCellWeight μ) (C.plateHitPattern n band) τ S ev U ∧
      U ⊆ S ∧ (ev.length : ℝ) ≤ 1/τ ∧
      (∀ p, μ (C.plateRowCarrier U ∩ band p) ≤ ENNReal.ofReal τ) ∧
      (∀ e ∈ ev, τ < (μ (C.plateRowCarrier e.2)).toReal) := by
  have hm := C.plateRowCarrier_mass μ n S (fun q hq => plateFrontier_length n (hS hq))
  have htot : plateRowMass (C.plateCellWeight μ) S ≤ 1 := by
    rw [← hm]
    simpa using (ENNReal.toReal_mono (by simp : μ Set.univ ≠ ⊤)
      (measure_mono (Set.subset_univ (C.plateRowCarrier S))))
  obtain ⟨ev,U,htr,hU,hdis,hcount,hbound⟩ :=
    plate_greedy_row (C.plateCellWeight μ) (fun _ => ENNReal.toReal_nonneg)
      (C.plateHitPattern n band) τ hτ S htot
  refine ⟨ev,U,htr,hU,hcount,?_,?_⟩
  · intro p
    have hcov := C.plateHitPattern_cover n band U (hU.trans hS) p
    have hb := C.plateRowCarrier_mass μ n (U ∩ C.plateHitPattern n band p)
      (fun q hq => plateFrontier_length n (hS (hU (Finset.mem_inter.mp hq).1)))
    apply (measure_mono hcov).trans
    rw [← ENNReal.ofReal_toReal (measure_ne_top μ (C.plateRowCarrier _))]
    exact ENNReal.ofReal_le_ofReal (hb.trans_le (hbound p))
  · intro e he
    rw [C.plateRowCarrier_mass μ n e.2
      (fun q hq => plateFrontier_length n (hS ((htr.event_subset e he).1 hq)))]
    exact htr.event_heavy e he

/-- Transfer the representative estimate to each pin of the first cell
using the actual geometric inclusion premise. -/
theorem plateActualPin_bound (C : FrostmanCube d) (μ : Measure (Fin d → ℝ))
    (U : Finset (RowCell d)) (band : P → Set (Fin d → ℝ))
    (cap : X → P → Set (Fin d → ℝ)) (τ : ℝ)
    (hbound : ∀ p, μ (C.plateRowCarrier U ∩ band p) ≤ ENNReal.ofReal τ)
    (pins : Set X) (hmove : ∀ x ∈ pins, ∀ p, cap x p ⊆ band p) :
    ∀ x ∈ pins, ∀ p, μ (C.plateRowCarrier U ∩ cap x p) ≤ ENNReal.ofReal τ := by
  intro x hx p
  exact (measure_mono (inter_subset_inter_right _ (hmove x hx p))).trans (hbound p)

/-- Every actual removed point is near its own event certificate, by the
whole-cell widening estimate. -/
theorem plateActualEvent_enlarged (C : FrostmanCube d) (μ : Measure (Fin d → ℝ))
    (n : ℕ) (g : P → (Fin d → ℝ) → ℝ) (K : ℝ≥0) (hg : ∀ p, LipschitzWith K (g p))
    (R τ : ℝ) {S U : Finset (RowCell d)} {ev : List (P × Finset (RowCell d))}
    (htr : PlateRowTrace (C.plateCellWeight μ)
      (C.plateHitPattern n (fun p => {y | g p y ≤ R})) τ S ev U) :
    ∀ e ∈ ev, ∀ y ∈ C.plateRowCarrier e.2, g e.1 y ≤ R +(K:ℝ)*(C.side/2^n) := by
  intro e he y hy
  obtain ⟨q,hq,hyq⟩ := mem_iUnion₂.mp hy
  exact C.plateHitPattern_enlarged n g K hg R e.1 q ((htr.event_subset e he).2 hq) y hyq

end
end FrostmanCube
end Falconer
