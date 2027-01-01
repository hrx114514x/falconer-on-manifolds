import Falconer.PlateActualDiffuseNearFullConsequences
import Falconer.PlateActualDiffuseNearFull
import Falconer.RadialLogStartingCap

/-! The actual delayed maximum-coordinate grid transfers without
renormalization to the Hilbert geometry used by the radial argument
and the final analytic prepared-pair estimates. -/
open Set MeasureTheory Metric Filter
open scoped ENNReal Topology
namespace Falconer
namespace FrostmanCube
noncomputable section
open Classical
set_option maxHeartbeats 2500000

variable {d : ℕ} {E : Type*} [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The genuine normalized Log plane condition used in the radial
bootstrap on the original Hilbert space. -/
def plateAmbientLogBand (Log : E × E → E) (x : E) (H : Submodule ℝ E)
    (r : ℝ) : Set E :=
  {y | ‖Hᗮ.orthogonalProjection (radialLogDirection Log x y)‖ ≤ r}

def plateAmbientCoarse (C D : FrostmanCube d) (coord : E ≃L[ℝ] (Fin d → ℝ))
    (G : ℕ → Finset (PlateAddr d × PlateAddr d)) (ω : ℝ) (N : ℕ) : Set (E × E) :=
  Prod.map coord coord ⁻¹' plateCoarseSet C D G ω N

theorem plateAmbientProduct_measure_eq
    (μ ν : Measure E) [SFinite μ] [SFinite ν]
    (coord : E ≃L[ℝ] (Fin d → ℝ))
    (A : Set ((Fin d → ℝ) × (Fin d → ℝ))) :
    (μ.prod ν) (Prod.map coord coord ⁻¹' A) =
      ((μ.map coord).prod (ν.map coord)) A := by
  have he : MeasurableEmbedding coord := coord.toHomeomorph.measurableEmbedding
  rw [Measure.map_prod_map μ ν he.measurable he.measurable,
    (he.prodMap he).map_apply]

theorem plateAmbientCoarse_measurable
    (C D : FrostmanCube d) (coord : E ≃L[ℝ] (Fin d → ℝ))
    (G : ℕ → Finset (PlateAddr d × PlateAddr d)) (ω : ℝ) (N : ℕ) :
    MeasurableSet (plateAmbientCoarse C D coord G ω N) :=
  (coord.continuous.measurable.prodMap coord.continuous.measurable)
    (plateTableSet_measurable C D _)

theorem plateAmbientCoarse_antitone
    (C D : FrostmanCube d) (coord : E ≃L[ℝ] (Fin d → ℝ))
    (G : ℕ → Finset (PlateAddr d × PlateAddr d)) {ω : ℝ} (hω : 0 ≤ ω)
    (href : ∀ j, G (j+1) ⊆ plateRefine (G j) 1) :
    Antitone (plateAmbientCoarse C D coord G ω) :=
  fun _ _ hij => preimage_mono (plateCoarseSet_antitone C D G ω hω href hij)

theorem plateAmbientCoarse_limit_eq
    (C D : FrostmanCube d) (coord : E ≃L[ℝ] (Fin d → ℝ))
    (G : ℕ → Finset (PlateAddr d × PlateAddr d)) (ω : ℝ) :
    (⋂ N, plateAmbientCoarse C D coord G ω N) =
      Prod.map coord coord ⁻¹' (⋂ N, plateCoarseSet C D G ω N) := by
  ext p; simp [plateAmbientCoarse]

theorem plateAmbientCoarse_mass
    (C D : FrostmanCube d) (coord : E ≃L[ℝ] (Fin d → ℝ))
    (μ ν : Measure E) [SFinite μ] [SFinite ν]
    (G : ℕ → Finset (PlateAddr d × PlateAddr d)) (ω : ℝ) (N : ℕ) :
    (μ.prod ν) (plateAmbientCoarse C D coord G ω N) =
      ((μ.map coord).prod (ν.map coord)) (plateCoarseSet C D G ω N) :=
  plateAmbientProduct_measure_eq μ ν coord _

theorem plateAmbientCoarse_limit_mass
    (C D : FrostmanCube d) (coord : E ≃L[ℝ] (Fin d → ℝ))
    (μ ν : Measure E) [SFinite μ] [SFinite ν]
    (G : ℕ → Finset (PlateAddr d × PlateAddr d)) (ω : ℝ) :
    (μ.prod ν) (⋂ N, plateAmbientCoarse C D coord G ω N) =
      ((μ.map coord).prod (ν.map coord)) (⋂ N, plateCoarseSet C D G ω N) := by
  rw [plateAmbientCoarse_limit_eq]
  exact plateAmbientProduct_measure_eq μ ν coord _

theorem plateAmbientCoarse_excess_mass
    (C D : FrostmanCube d) (coord : E ≃L[ℝ] (Fin d → ℝ))
    (μ ν : Measure E) [SFinite μ] [SFinite ν]
    (G : ℕ → Finset (PlateAddr d × PlateAddr d)) (ω : ℝ) (N : ℕ) :
    (μ.prod ν) (plateAmbientCoarse C D coord G ω N \
        (⋂ n, plateAmbientCoarse C D coord G ω n)) =
      ((μ.map coord).prod (ν.map coord)) (plateCoarseSet C D G ω N \
        (⋂ n, plateCoarseSet C D G ω n)) := by
  rw [plateAmbientCoarse_limit_eq]
  change (μ.prod ν) (Prod.map coord coord ⁻¹' (plateCoarseSet C D G ω N \
      (⋂ n, plateCoarseSet C D G ω n))) = _
  exact plateAmbientProduct_measure_eq μ ν coord _

/-- Fibre cap tests transport *exactly*, including arbitrary (not
necessarily measurable) plane bands, because the coordinate map is
a measurable equivalence. -/
theorem plateAmbientCoarse_fibre_cap_eq
    (C D : FrostmanCube d) (coord : E ≃L[ℝ] (Fin d → ℝ))
    (μ ν : Measure E) (Log : E × E → E)
    (G : ℕ → Finset (PlateAddr d × PlateAddr d)) (ω : ℝ) (N : ℕ)
    (x y : E) (H : Submodule ℝ E) (r : ℝ) :
    ν ({z | (x,z) ∈ plateAmbientCoarse C D coord G ω N} ∩ plateAmbientLogBand Log x H r) =
      (ν.map coord) ({z | (coord x,z) ∈ plateCoarseSet C D G ω N} ∩
        plateGridDirectionBand (fun p => Log (coord.symm p.1,coord.symm p.2)) (coord x) H r) ∧
    μ ({z | (z,y) ∈ plateAmbientCoarse C D coord G ω N} ∩ plateAmbientLogBand Log y H r) =
      (μ.map coord) ({z | (z,coord y) ∈ plateCoarseSet C D G ω N} ∩
        plateGridDirectionBand (fun p => Log (coord.symm p.1,coord.symm p.2)) (coord y) H r) := by
  have he : MeasurableEmbedding coord := coord.toHomeomorph.measurableEmbedding
  constructor <;> rw [he.map_apply] <;> congr 1 <;> ext z <;>
    simp [plateAmbientCoarse,plateAmbientLogBand,plateGridDirectionBand,
      plateGridUnitLog,radialLogDirection,Prod.map]

theorem plateAmbientCoarse_caps
    (C D : FrostmanCube d) (coord : E ≃L[ℝ] (Fin d → ℝ))
    (μ ν : Measure E) (Log : E × E → E)
    (G : ℕ → Finset (PlateAddr d × PlateAddr d)) (ω : ℝ) (N : ℕ) (k : ℕ)
    (r : ℝ) (B : ℝ≥0∞)
    (h₁ : ∀ x ∈ C.carrier, ∀ H : {H : Submodule ℝ E // Module.finrank ℝ H = k},
      (ν.map coord) ({z | (x,z) ∈ plateCoarseSet C D G ω N} ∩
        plateGridDirectionBand (fun p => Log (coord.symm p.1,coord.symm p.2)) x H.1 r) ≤ B)
    (h₂ : ∀ y ∈ D.carrier, ∀ H : {H : Submodule ℝ E // Module.finrank ℝ H = k},
      (μ.map coord) ({z | (z,y) ∈ plateCoarseSet C D G ω N} ∩
        plateGridDirectionBand (fun p => Log (coord.symm p.1,coord.symm p.2)) y H.1 r) ≤ B) :
    (∀ x : E, ∀ H : {H : Submodule ℝ E // Module.finrank ℝ H = k},
      ν ({z | (x,z) ∈ plateAmbientCoarse C D coord G ω N} ∩ plateAmbientLogBand Log x H.1 r) ≤ B) ∧
    (∀ y : E, ∀ H : {H : Submodule ℝ E // Module.finrank ℝ H = k},
      μ ({z | (z,y) ∈ plateAmbientCoarse C D coord G ω N} ∩ plateAmbientLogBand Log y H.1 r) ≤ B) := by
  constructor
  · intro x H
    rw [(plateAmbientCoarse_fibre_cap_eq C D coord μ ν Log G ω N x x H.1 r).1]
    by_cases hx : coord x ∈ C.carrier
    · exact h₁ _ hx _
    · have he : {z | (coord x,z) ∈ plateCoarseSet C D G ω N} = ∅ := by
        ext z; simp only [mem_setOf_eq,mem_empty_iff_false,iff_false]
        intro hz
        obtain ⟨a,b,hab,ha,hb⟩ := (plateTable_mem C D _ _ _).mp hz
        exact hx (C.descend_subset a ha)
      rw [he,empty_inter,measure_empty]; exact bot_le
  · intro y H
    rw [(plateAmbientCoarse_fibre_cap_eq C D coord μ ν Log G ω N y y H.1 r).2]
    by_cases hy : coord y ∈ D.carrier
    · exact h₂ _ hy _
    · have he : {z | (z,coord y) ∈ plateCoarseSet C D G ω N} = ∅ := by
        ext z; simp only [mem_setOf_eq,mem_empty_iff_false,iff_false]
        intro hz
        obtain ⟨a,b,hab,ha,hb⟩ := (plateTable_mem C D _ _ _).mp hz
        exact hy (D.descend_subset b hb)
      rw [he,empty_inter,measure_empty]; exact bot_le

/-- In original Hilbert coordinates the grouped rectangles remain
measurable and retain the exact source-cell count. -/
theorem plateAmbientCoarse_grouped_rectangles
    (C D : FrostmanCube d) (coord : E ≃L[ℝ] (Fin d → ℝ))
    (G : ℕ → Finset (PlateAddr d × PlateAddr d)) (ω : ℝ)
    (hω : 0 ≤ ω) (hω1 : ω ≤ 1)
    (hG : ∀ j, plateDepth j (G j)) (N : ℕ) :
    ∃ I : Finset (PlateAddr d), (I.card:ℝ) ≤ (2:ℝ)^((d:ℝ)*ω*N) ∧
      ∃ A B : PlateAddr d → Set E, (∀ i ∈ I, MeasurableSet (A i) ∧ MeasurableSet (B i)) ∧
        plateAmbientCoarse C D coord G ω N = ⋃ i ∈ I, A i ×ˢ B i := by
  obtain ⟨I,hI,he,hm⟩ := plateCoarseSet_grouped_rectangles C D G ω hω hω1 hG N
  refine ⟨I,hI,fun a => coord ⁻¹' (C.descend a).carrier,
    fun a => coord ⁻¹' plateRowSet D (G (plateCoarseDepth ω N)) a,?_,?_⟩
  · intro a ha
    exact ⟨coord.continuous.measurable (hm a ha).1,coord.continuous.measurable (hm a ha).2⟩
  · ext p; simp only [plateAmbientCoarse,he,mem_preimage,mem_iUnion,mem_prod,Prod.map]

end
end FrostmanCube
end Falconer
