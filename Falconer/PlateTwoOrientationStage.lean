import Falconer.PlateGridTable
import Falconer.PlateActualRowSelection

/-! Execute both orientations of the actual finite table. Second
deletions only remove pairs, and hence cannot increase first-side
band masses. The two orientation labels belong to disjoint differences. -/
namespace Falconer
namespace FrostmanCube
open Set MeasureTheory
open scoped ENNReal BigOperators
noncomputable section
variable {d e : ℕ} {P Q : Type*}

def plateKeepRows (T : Finset (PlateAddr d × PlateAddr e))
    (U : PlateAddr d → Finset (PlateAddr e)) : Finset (PlateAddr d × PlateAddr e) :=
  T.filter fun p => p.2 ∈ U p.1

theorem plateKeepRows_subset (T : Finset (PlateAddr d × PlateAddr e))
    (U : PlateAddr d → Finset (PlateAddr e)) : plateKeepRows T U ⊆ T :=
  Finset.filter_subset _ _

theorem plateKeepRows_eq (T : Finset (PlateAddr d × PlateAddr e))
    (U : PlateAddr d → Finset (PlateAddr e)) (hU : ∀ a, U a ⊆ plateRow T a)
    (a : PlateAddr d) : plateRow (plateKeepRows T U) a = U a := by
  ext b
  simp only [mem_plateRow,plateKeepRows,Finset.mem_filter]
  exact ⟨And.right,fun hb => ⟨mem_plateRow.mp (hU a hb),hb⟩⟩

theorem plateRow_mono {S T : Finset (PlateAddr d × PlateAddr e)} (h : S ⊆ T)
    (a : PlateAddr d) : plateRow S a ⊆ plateRow T a :=
  fun _ hb => mem_plateRow.mpr (h (mem_plateRow.mp hb))

def plateSwap (T : Finset (PlateAddr d × PlateAddr e)) : Finset (PlateAddr e × PlateAddr d) :=
  T.image Prod.swap

@[simp] theorem mem_plateSwap {T : Finset (PlateAddr d × PlateAddr e)}
    {a : PlateAddr d} {b : PlateAddr e} : (b,a) ∈ plateSwap T ↔ (a,b) ∈ T := by
  constructor
  · intro h
    obtain ⟨⟨x,y⟩,hxy,he⟩ := Finset.mem_image.mp h
    simp only [Prod.swap, Prod.mk.injEq] at he
    rcases he with ⟨rfl,rfl⟩
    exact hxy
  · intro h
    exact Finset.mem_image.mpr ⟨(a,b),h,rfl⟩

@[simp] theorem plateSwap_swap (T : Finset (PlateAddr d × PlateAddr e)) :
    plateSwap (plateSwap T) = T := by
  ext p
  rcases p with ⟨a,b⟩
  simp

theorem plateSwap_mono {S T : Finset (PlateAddr d × PlateAddr e)} (h : S ⊆ T) :
    plateSwap S ⊆ plateSwap T := by
  rintro ⟨b,a⟩ hb
  exact mem_plateSwap.mpr (h (mem_plateSwap.mp hb))

theorem plateSwap_depth {T : Finset (PlateAddr d × PlateAddr e)} {n : ℕ}
    (hT : plateDepth n T) : plateDepth n (plateSwap T) := by
  rintro ⟨b,a⟩ h
  exact ⟨(hT _ (mem_plateSwap.mp h)).2,(hT _ (mem_plateSwap.mp h)).1⟩

theorem plateKeepRows_depth {T : Finset (PlateAddr d × PlateAddr e)} {n : ℕ}
    (hT : plateDepth n T) (U : PlateAddr d → Finset (PlateAddr e)) :
    plateDepth n (plateKeepRows T U) := fun p hp => hT p (plateKeepRows_subset T U hp)

theorem plateRow_frontier (T : Finset (PlateAddr d × PlateAddr e)) (n : ℕ)
    (hT : plateDepth n T) (a : PlateAddr d) : plateRow T a ⊆ frontier n [] := by
  intro b hb
  exact (frontier_spec n).mpr ⟨b,(hT _ (mem_plateRow.mp hb)).2,by simp⟩

/-- All actual rows may be chosen simultaneously. The result records
the finite event list at each row, its original row trace, and the
actual original-measure band bound. -/
theorem plateTable_selectRows (D : FrostmanCube e) (ν : Measure (Fin e → ℝ))
    [IsProbabilityMeasure ν] (n : ℕ) (T : Finset (PlateAddr d × PlateAddr e))
    (hT : plateDepth n T) (band : PlateAddr d → P → Set (Fin e → ℝ)) (τ : ℝ)
    (hτ : 0 < τ) :
    ∃ F : Finset (PlateAddr d × PlateAddr e), F ⊆ T ∧
      ∃ events : PlateAddr d → List (P × Finset (PlateAddr e)),
        (∀ a, PlateRowTrace (D.plateCellWeight ν) (D.plateHitPattern n (band a)) τ
          (plateRow T a) (events a) (plateRow F a)) ∧
        (∀ a, ((events a).length : ℝ) ≤ 1/τ) ∧
        (∀ a p, ν (plateRowSet D F a ∩ band a p) ≤ ENNReal.ofReal τ) := by
  classical
  have hx := fun a : PlateAddr d =>
    D.plateActualRowSelection ν n (plateRow T a) (plateRow_frontier T n hT a) (band a) τ hτ
  choose ev U hu hsub hcount hbound hweight using hx
  let F := plateKeepRows T U
  have hrow := plateKeepRows_eq T U hsub
  refine ⟨F,plateKeepRows_subset T U,ev,?_,hcount,?_⟩
  · intro a
    rw [hrow a]
    exact hu a
  · intro a p
    change ν (D.plateRowCarrier (plateRow F a) ∩ band a p) ≤ _
    rw [hrow a]
    exact hbound a p

/-- Exactly the pairs in the oriented table difference receive an
event label for that row. The label cannot include a surviving pair. -/
theorem plateTable_removed_label_iff
    (T F : Finset (PlateAddr d × PlateAddr e))
    (w : PlateAddr e → ℝ) (pattern : PlateAddr d → P → Finset (PlateAddr e)) (τ : ℝ)
    (ev : PlateAddr d → List (P × Finset (PlateAddr e)))
    (htrace : ∀ a, PlateRowTrace w (pattern a) τ (plateRow T a) (ev a) (plateRow F a))
    (a : PlateAddr d) (b : PlateAddr e) :
    (a,b) ∈ T \ F ↔ ∃ t ∈ ev a, b ∈ t.2 := by
  constructor
  · intro hab
    rcases (htrace a).membership_partition b |>.mp (mem_plateRow.mpr (Finset.mem_sdiff.mp hab).1) with h | h
    · exact False.elim ((Finset.mem_sdiff.mp hab).2 (mem_plateRow.mp h))
    · exact h
  · rintro ⟨t,ht,hb⟩
    refine Finset.mem_sdiff.mpr ⟨mem_plateRow.mp (((htrace a).event_subset t ht).1 hb),?_⟩
    intro hab
    exact (Finset.disjoint_left.mp ((htrace a).event_disjoint_final t ht)) hb (mem_plateRow.mpr hab)

/-- Two-sided stage on actual coordinate rows with distinct oriented
event lists. Row mass bounds use original probabilities, not normalized
post-deletion laws. -/
theorem plateTwoOrientationStage (C : FrostmanCube d) (D : FrostmanCube e)
    (μ : Measure (Fin d → ℝ)) (ν : Measure (Fin e → ℝ))
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (n : ℕ) (T : Finset (PlateAddr d × PlateAddr e))
    (hT : plateDepth n T) (band : PlateAddr d → P → Set (Fin e → ℝ))
    (reverseBand : PlateAddr e → Q → Set (Fin d → ℝ)) (τ : ℝ) (hτ : 0 < τ) :
    ∃ F G : Finset (PlateAddr d × PlateAddr e), G ⊆ F ∧ F ⊆ T ∧
      ∃ first : PlateAddr d → List (P × Finset (PlateAddr e)),
      ∃ reverse : PlateAddr e → List (Q × Finset (PlateAddr d)),
        (∀ a, PlateRowTrace (D.plateCellWeight ν) (D.plateHitPattern n (band a)) τ
          (plateRow T a) (first a) (plateRow F a)) ∧
        (∀ b, PlateRowTrace (C.plateCellWeight μ) (C.plateHitPattern n (reverseBand b)) τ
          (plateRow (plateSwap F) b) (reverse b) (plateRow (plateSwap G) b)) ∧
        (∀ a, ((first a).length : ℝ) ≤ 1/τ) ∧
        (∀ b, ((reverse b).length : ℝ) ≤ 1/τ) ∧
        (∀ a p, ν (plateRowSet D G a ∩ band a p) ≤ ENNReal.ofReal τ) ∧
        (∀ b q, μ (plateRowSet C (plateSwap G) b ∩ reverseBand b q) ≤ ENNReal.ofReal τ) ∧
        Disjoint (T \ F) (F \ G) := by
  obtain ⟨F,hF,ef,htf,hcf,hbf⟩ := plateTable_selectRows D ν n T hT band τ hτ
  have hfdepth : plateDepth n F := fun p hp => hT p (hF hp)
  obtain ⟨J,hJ,er,htr,hcr,hbr⟩ :=
    plateTable_selectRows C μ n (plateSwap F) (plateSwap_depth hfdepth) reverseBand τ hτ
  let G := plateSwap J
  have hg : G ⊆ F := by
    simpa [G] using plateSwap_mono hJ
  refine ⟨F,G,hg,hF,ef,er,htf,?_,hcf,hcr,?_,?_,?_⟩
  · simpa [G] using htr
  · intro a p
    have hm := D.plateRowCarrier_mono (plateRow_mono hg a)
    exact (measure_mono (inter_subset_inter_left _ hm)).trans (hbf a p)
  · simpa [G] using hbr
  · exact Finset.disjoint_left.mpr (fun _ ha hb => (Finset.mem_sdiff.mp ha).2 (Finset.mem_sdiff.mp hb).1)

end
end FrostmanCube
end Falconer
