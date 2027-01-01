import Falconer.RadialActualAncestryTrim

/-! Class-density pruning is a witness-only deletion. The full original
class and every conditional source law remain fixed and include the
deleted witnesses. Exact mass costs use all disjoint original parents.
-/
namespace Falconer
namespace FrostmanCube
noncomputable section
open Set MeasureTheory
open scoped ENNReal

variable {d : ℕ}

def radialClassThinAt (C : FrostmanCube d) (μ : Measure (Fin d → ℝ))
    (K : Set (Fin d → ℝ)) (ε : ℝ≥0∞) (i : ℕ) : Set (Fin d → ℝ) :=
  K ∩ ⋃ p ∈ (frontier i []).filter
    (fun p => μ (K ∩ (C.descend p).carrier) < ε * μ (C.descend p).carrier),
    (C.descend p).carrier

theorem radialClassThinAt_measurable (C : FrostmanCube d) (μ : Measure (Fin d → ℝ))
    (K : Set (Fin d → ℝ)) (hK : MeasurableSet K) (ε : ℝ≥0∞) (i : ℕ) :
    MeasurableSet (C.radialClassThinAt μ K ε i) :=
  hK.inter (Finset.measurableSet_biUnion _ fun p _ => (C.descend p).carrier_measurable)

theorem radialClassThinAt_mass (C : FrostmanCube d) (μ : Measure (Fin d → ℝ))
    (K : Set (Fin d → ℝ)) (ε : ℝ≥0∞) (i : ℕ) :
    μ (C.radialClassThinAt μ K ε i) ≤ ε * μ C.carrier := by
  let S := (frontier i ([] : List (Fin d → Bool))).filter
    (fun p => μ (K ∩ (C.descend p).carrier) < ε * μ (C.descend p).carrier)
  have he : C.radialClassThinAt μ K ε i = ⋃ p ∈ S, K ∩ (C.descend p).carrier := by
    ext z
    constructor
    · rintro ⟨hK,hz⟩
      obtain ⟨p,hp,hzp⟩ := mem_iUnion₂.mp hz
      exact mem_iUnion₂.mpr ⟨p,hp,hK,hzp⟩
    · intro hz
      obtain ⟨p,hp,hK,hzp⟩ := mem_iUnion₂.mp hz
      exact ⟨hK,mem_iUnion₂.mpr ⟨p,hp,hzp⟩⟩
  rw [he]
  apply (measure_biUnion_finset_le _ _).trans
  calc
    _ ≤ ∑ p ∈ S, ε * μ (C.descend p).carrier :=
      Finset.sum_le_sum fun p hp => (Finset.mem_filter.mp hp).2.le
    _ = ε * ∑ p ∈ S, μ (C.descend p).carrier := (Finset.mul_sum _ _ _).symm
    _ ≤ ε * ∑ p ∈ frontier i [], μ (C.descend p).carrier := by
      apply mul_le_mul_left'
      exact Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
    _ = _ := by rw [← C.frontier_physical_mass μ i []]; rfl

def radialClassDensityBad {L : Type*} (C : FrostmanCube d) (μ : Measure (Fin d → ℝ))
    (S : Finset L) (K : L → Set (Fin d → ℝ)) (ε : ℝ≥0∞) (N : ℕ) : Set (Fin d → ℝ) :=
  ⋃ l ∈ S, ⋃ i ∈ Finset.range (N+1), C.radialClassThinAt μ (K l) ε i

theorem radialClassDensityBad_measurable {L : Type*} (C : FrostmanCube d)
    (μ : Measure (Fin d → ℝ)) (S : Finset L) (K : L → Set (Fin d → ℝ))
    (hK : ∀ l, MeasurableSet (K l)) (ε : ℝ≥0∞) (N : ℕ) :
    MeasurableSet (C.radialClassDensityBad μ S K ε N) :=
  S.measurableSet_biUnion fun l _ => (Finset.range (N+1)).measurableSet_biUnion fun i _ =>
    C.radialClassThinAt_measurable μ (K l) (hK l) ε i

theorem radialClassDensityBad_mass {L : Type*} (C : FrostmanCube d)
    (μ : Measure (Fin d → ℝ)) (S : Finset L) (K : L → Set (Fin d → ℝ)) (ε : ℝ≥0∞) (N : ℕ) :
    μ (C.radialClassDensityBad μ S K ε N) ≤
      (↑S.card:ℝ≥0∞) * ((N+1:ℕ):ℝ≥0∞) * (ε * μ C.carrier) := by
  apply (measure_biUnion_finset_le _ _).trans
  calc
    _ ≤ ∑ _l ∈ S, ∑ _i ∈ Finset.range (N+1), ε * μ C.carrier := by
      apply Finset.sum_le_sum
      intro l hl
      exact (measure_biUnion_finset_le _ _).trans
        (Finset.sum_le_sum fun i _ => C.radialClassThinAt_mass μ (K l) ε i)
    _ = _ := by simp [nsmul_eq_mul,mul_assoc]

theorem radialClassDensityBad_avoid {L : Type*} (C : FrostmanCube d)
    (μ : Measure (Fin d → ℝ)) (S : Finset L) (K : L → Set (Fin d → ℝ))
    (ε : ℝ≥0∞) (N : ℕ) {z : Fin d → ℝ} (hgood : z ∉ C.radialClassDensityBad μ S K ε N)
    {l : L} (hl : l ∈ S) (hz : z ∈ K l) {i : ℕ} (hi : i≤N)
    (p : List (Fin d → Bool)) (hp : p.length=i) (hzp : z ∈ (C.descend p).carrier) :
    ε * μ (C.descend p).carrier ≤ μ (K l ∩ (C.descend p).carrier) := by
  apply le_of_not_gt
  intro hb
  have hpf : p ∈ frontier i [] := (frontier_spec _).mpr ⟨p,hp,rfl⟩
  apply hgood
  exact mem_iUnion₂.mpr ⟨l,hl,mem_iUnion₂.mpr ⟨i,Finset.mem_range.mpr (by omega),
    ⟨hz,mem_iUnion₂.mpr ⟨p,Finset.mem_filter.mpr ⟨hpf,hb⟩,hzp⟩⟩⟩⟩

/-- Exact actual labels' class-density witness deletion, bounded by the
true finite label count already proved from retained leaf mass. -/
theorem radialOriginalClassDensityBad_bound (C : FrostmanCube d)
    (μ : Measure (Fin d → ℝ)) [IsProbabilityMeasure μ] (hroot : μ C.carrier = 1)
    (lam : ℝ) (N : ℕ) (hN : 0<N) (step : ℝ) (hstep : 0<step)
    (depths : List ℕ) (hdepth : ∀ j ∈ depths, j≤N) (B : ℕ)
    (hB : (d:ℝ)+lam ≤ (B:ℝ)*step) :
    let R := (2:ℝ)^N
    let ε := ENNReal.ofReal (R^(-lam))
    let P := C.radialRetainedLeaves μ ε N
    let S := P.image (C.radialOriginalLabel μ R step depths)
    let K := C.radialOriginalClass μ R step depths P
    μ (C.radialClassDensityBad μ S K ε N) ≤
      (↑((B+1)^depths.length):ℝ≥0∞) * ((N+1:ℕ):ℝ≥0∞) * ε := by
  dsimp
  apply (C.radialClassDensityBad_mass μ _ _ _ N).trans
  rw [hroot,mul_one]
  gcongr
  exact_mod_cast C.radialRetainedLeaves_labelCount μ hroot lam N hN step hstep depths hdepth B hB

/-- The original class law in a parent meeting a retained witness has a
positive denominator controlled below by the original parent mass. -/
theorem radialClassDensityBad_parent_pos {L : Type*} (C : FrostmanCube d)
    (μ : Measure (Fin d → ℝ)) [IsFiniteMeasure μ] (S : Finset L)
    (K : L → Set (Fin d → ℝ)) (hK : ∀ l, MeasurableSet (K l))
    (ε : ℝ≥0∞) (hε : ε≠0) (N : ℕ) {z : Fin d → ℝ}
    (hgood : z ∉ C.radialClassDensityBad μ S K ε N) {l : L}
    (hl : l∈S) (hz : z∈K l) {i : ℕ} (hi : i≤N)
    (p : List (Fin d → Bool)) (hp : p.length=i) (hzp : z ∈ (C.descend p).carrier)
    (hm : μ (C.descend p).carrier ≠ 0) :
    (μ.restrict (K l)) (C.descend p).carrier ≠ 0 ∧
      ε * μ (C.descend p).carrier ≤ (μ.restrict (K l)) (C.descend p).carrier := by
  have h := C.radialClassDensityBad_avoid μ S K ε N hgood hl hz hi p hp hzp
  rw [Measure.restrict_apply' (hK l),inter_comm]
  exact ⟨ne_of_gt ((ENNReal.mul_pos hε hm).trans_le h),h⟩

end
end FrostmanCube
end Falconer
