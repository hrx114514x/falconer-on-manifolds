import Falconer.PlateActualInitialTrace

/-! Applying the actual trace payment to the very same delayed greedy
grid requires no new count or trace hypotheses. The stage witnesses
and bound are taken from the exact chosen tables. -/
open Set MeasureTheory
open scoped ENNReal
namespace Falconer
namespace FrostmanCube
noncomputable section
open Classical
set_option maxHeartbeats 1500000

variable {d : ℕ} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

variable (C D : FrostmanCube d) (μ ν : Measure (Fin d → ℝ))
  [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  (Log revLog : (Fin d → ℝ) × (Fin d → ℝ) → E)
  (M₀ L₀ M₁ L₁ : ℝ) (k start : ℕ) (b α : ℝ)

local notation "band" => plateGridScaleBand C Log M₀ L₀ k
local notation "revBand" => plateGridScaleBand D revLog M₁ L₁ k
local notation "τ" => (fun n : ℕ => (plateScale n)^b)
private theorem plateActualInitial_tauPos (b : ℝ) (n : ℕ) : 0 < (plateScale n)^b := by
  unfold plateScale; positivity
local notation "hτ" => plateActualInitial_tauPos b
local notation "J" => plateInitialEnd α start
local notation "I" => Finset.Ico start J
local notation "Choice" => plateDelayedChoice C D μ ν band revBand τ hτ start
local notation "Seq" => plateDelayedSeq C D μ ν band revBand τ hτ start

/-- Specialize an actual batch payment theorem, whose premises are
the genuine trace, depth and length count, to the first orientation
of the exact delayed greedy construction. -/
theorem plateActualInitial_delayed_first
    (Z : ℝ≥0∞)
    (hpay : ∀ (G F : ℕ → Finset (PlateAddr d × PlateAddr d)),
      (∀ n ∈ I, plateDepth (n+1) (G n)) →
      ∀ (ev : ℕ → PlateAddr d → List (ActualRankLabel E k × Finset (PlateAddr d))),
      (∀ n ∈ I, ∀ a,
        PlateRowTrace (D.plateCellWeight ν)
          (D.plateHitPattern (n+1) (fun H : ActualRankLabel E k =>
              plateGridRepBand C Log M₀ L₀ (n+1) a H.1))
          ((plateScale (n+1))^b) (plateRow (G n) a) (ev n a) (plateRow (F n) a)) →
      (∀ n ∈ I, ∀ a, (ev n a).length ≤ ⌊1/(plateScale (n+1))^b⌋₊) →
      (ν.prod μ) (plateBatchRelation C D G ev I) ≤ Z) :
    (μ.prod ν) (⋃ n ∈ I, plateDelayedFirstLoss C D μ ν band revBand τ hτ start n) ≤ Z := by
  have hh := hpay (fun n => plateRefine (Seq n).1 1) (fun n => (Choice n).firstTable)
    (fun n _ => plateRefine_depth _ n 1 (Seq n).2) (fun n => (Choice n).first)
    (fun n _ => (Choice n).traceFirst) (fun n _ a => Nat.le_floor ((Choice n).countFirst a))
  rw [plateDelayedBatch_first_exact C D μ ν band revBand τ hτ start J] at hh
  have hm : MeasurableSet (⋃ n ∈ I, plateDelayedFirstLoss C D μ ν band revBand τ hτ start n) :=
    (Finset.Ico start J).measurableSet_biUnion fun n _ => plateTableSet_measurable C D _
  rw [← Measure.prod_swap, Measure.map_apply measurable_swap hm]
  exact hh

/-- The reverse orientation uses the swapped retained first table, and
its exact trace counts, without replacing the original law. -/
theorem plateActualInitial_delayed_reverse
    (Z : ℝ≥0∞)
    (hpay : ∀ (G F : ℕ → Finset (PlateAddr d × PlateAddr d)),
      (∀ n ∈ I, plateDepth (n+1) (G n)) →
      ∀ (ev : ℕ → PlateAddr d → List (ActualRankLabel E k × Finset (PlateAddr d))),
      (∀ n ∈ I, ∀ a,
        PlateRowTrace (C.plateCellWeight μ)
          (C.plateHitPattern (n+1) (fun H : ActualRankLabel E k =>
              plateGridRepBand D revLog M₁ L₁ (n+1) a H.1))
          ((plateScale (n+1))^b) (plateRow (G n) a) (ev n a) (plateRow (F n) a)) →
      (∀ n ∈ I, ∀ a, (ev n a).length ≤ ⌊1/(plateScale (n+1))^b⌋₊) →
      (μ.prod ν) (plateBatchRelation D C G ev I) ≤ Z) :
    (μ.prod ν) (⋃ n ∈ I, plateDelayedReverseLoss C D μ ν band revBand τ hτ start n) ≤ Z := by
  have hh := hpay (fun n => plateSwap (Choice n).firstTable) (fun n => plateSwap (Choice n).table)
    (fun n _ => plateSwap_depth (fun p hp => plateRefine_depth _ n 1
      (Seq n).2 p ((Choice n).firstSub hp)))
    (fun n => (Choice n).reverse)
    (fun n _ => (Choice n).traceReverse) (fun n _ a => Nat.le_floor ((Choice n).countReverse a))
  rw [plateDelayedBatch_reverse_exact C D μ ν band revBand τ hτ start J] at hh
  exact hh

end
end FrostmanCube
end Falconer
