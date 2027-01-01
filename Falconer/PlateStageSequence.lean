import Falconer.PlateTwoOrientationStage

/-! Actual recursive sequence of finite coarse tables, with all stage
certificates retained as objects in the construction. -/
open Set MeasureTheory
open scoped ENNReal
namespace Falconer
namespace FrostmanCube
noncomputable section
variable {d e : ℕ} {P Q : Type*}

structure PlateStageData (C : FrostmanCube d) (D : FrostmanCube e)
    (μ : Measure (Fin d → ℝ)) (ν : Measure (Fin e → ℝ))
    (n : ℕ) (T : Finset (PlateAddr d × PlateAddr e))
    (band : PlateAddr d → P → Set (Fin e → ℝ))
    (revBand : PlateAddr e → Q → Set (Fin d → ℝ)) (τ : ℝ) where
  firstTable : Finset (PlateAddr d × PlateAddr e)
  table : Finset (PlateAddr d × PlateAddr e)
  firstSub : firstTable ⊆ T
  tableSub : table ⊆ firstTable
  first : PlateAddr d → List (P × Finset (PlateAddr e))
  reverse : PlateAddr e → List (Q × Finset (PlateAddr d))
  traceFirst : ∀ a, PlateRowTrace (D.plateCellWeight ν) (D.plateHitPattern n (band a)) τ
    (plateRow T a) (first a) (plateRow firstTable a)
  traceReverse : ∀ b, PlateRowTrace (C.plateCellWeight μ) (C.plateHitPattern n (revBand b)) τ
    (plateRow (plateSwap firstTable) b) (reverse b) (plateRow (plateSwap table) b)
  countFirst : ∀ a, ((first a).length : ℝ) ≤ 1/τ
  countReverse : ∀ b, ((reverse b).length : ℝ) ≤ 1/τ
  firstBound : ∀ a p, ν (plateRowSet D table a ∩ band a p) ≤ ENNReal.ofReal τ
  reverseBound : ∀ b q, μ (plateRowSet C (plateSwap table) b ∩ revBand b q) ≤ ENNReal.ofReal τ
  disjointLoss : Disjoint (T \ firstTable) (firstTable \ table)

def choosePlateStage (C : FrostmanCube d) (D : FrostmanCube e)
    (μ : Measure (Fin d → ℝ)) (ν : Measure (Fin e → ℝ))
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (n : ℕ) (T : Finset (PlateAddr d × PlateAddr e)) (hT : plateDepth n T)
    (band : PlateAddr d → P → Set (Fin e → ℝ))
    (revBand : PlateAddr e → Q → Set (Fin d → ℝ)) (τ : ℝ) (hτ : 0 < τ) :
    PlateStageData C D μ ν n T band revBand τ := Classical.choice (by
  obtain ⟨F,G,hGF,hFT,ef,er,htf,htr,hcf,hcr,hbf,hbr,hd⟩ :=
    plateTwoOrientationStage C D μ ν n T hT band revBand τ hτ
  exact ⟨⟨F,G,hFT,hGF,ef,er,htf,htr,hcf,hcr,hbf,hbr,hd⟩⟩)

variable (C : FrostmanCube d) (D : FrostmanCube e)
  (μ : Measure (Fin d → ℝ)) (ν : Measure (Fin e → ℝ))
  [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  (band : ℕ → PlateAddr d → P → Set (Fin e → ℝ))
  (revBand : ℕ → PlateAddr e → Q → Set (Fin d → ℝ))
  (τ : ℕ → ℝ) (hτ : ∀ n, 0 < τ n)

def plateStageSeq : (j : ℕ) → {T : Finset (PlateAddr d × PlateAddr e) // plateDepth j T}
  | 0 => ⟨{([],[])},by simp [plateDepth]⟩
  | j+1 =>
    let prev := plateStageSeq j
    let s := choosePlateStage C D μ ν (j+1) (plateRefine prev.1 1)
      (plateRefine_depth prev.1 j 1 prev.2) (band (j+1)) (revBand (j+1)) (τ (j+1)) (hτ (j+1))
    ⟨s.table,fun p hp => plateRefine_depth prev.1 j 1 prev.2 p (s.firstSub (s.tableSub hp))⟩

def plateStageSeqChoice (j : ℕ) :
    PlateStageData C D μ ν (j+1)
      (plateRefine (plateStageSeq C D μ ν band revBand τ hτ j).1 1)
      (band (j+1)) (revBand (j+1)) (τ (j+1)) :=
  choosePlateStage C D μ ν (j+1) _
    (plateRefine_depth _ j 1 (plateStageSeq C D μ ν band revBand τ hτ j).2)
    (band (j+1)) (revBand (j+1)) (τ (j+1)) (hτ (j+1))

theorem plateStageSeqChoice_table (j : ℕ) :
    (plateStageSeqChoice C D μ ν band revBand τ hτ j).table =
      (plateStageSeq C D μ ν band revBand τ hτ (j+1)).1 := by
  rfl

theorem plateStageSeq_refinement (j : ℕ) :
    (plateStageSeq C D μ ν band revBand τ hτ (j+1)).1 ⊆
      plateRefine (plateStageSeq C D μ ν band revBand τ hτ j).1 1 := by
  rw [← plateStageSeqChoice_table C D μ ν band revBand τ hτ j]
  let s := plateStageSeqChoice C D μ ν band revBand τ hτ j
  exact s.tableSub.trans s.firstSub

theorem plateStageSeq_antitone :
    Antitone (fun j => plateTableSet C D (plateStageSeq C D μ ν band revBand τ hτ j).1) :=
  plateTable_antitone C D _ (plateStageSeq_refinement C D μ ν band revBand τ hτ)

theorem plateStageSeq_bands (j : ℕ) :
    (∀ a p, ν (plateRowSet D (plateStageSeq C D μ ν band revBand τ hτ (j+1)).1 a ∩ band (j+1) a p) ≤
      ENNReal.ofReal (τ (j+1))) ∧
    (∀ b q, μ (plateRowSet C (plateSwap (plateStageSeq C D μ ν band revBand τ hτ (j+1)).1) b ∩ revBand (j+1) b q) ≤
      ENNReal.ofReal (τ (j+1))) := by
  rw [← plateStageSeqChoice_table C D μ ν band revBand τ hτ j]
  let s := plateStageSeqChoice C D μ ν band revBand τ hτ j
  exact ⟨s.firstBound,s.reverseBound⟩

end
end FrostmanCube
end Falconer
