import Falconer.ActualLiteralCanonicalSupport
import Falconer.ActualNamedShellGraphChild
import Falconer.ActualNearShellTransform
import Falconer.ActualGraphChildNearPower
open Set MeasureTheory Metric Filter
namespace Falconer
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {d : ℕ}

/-- Inserting the genuine original class support into a near cell
does not alter the graph endpoint measure; the far remainder is
therefore literally the same one used on the original parents. -/
theorem shellGraphCellMeasure_near_class_inter
    (S : Set E) (F : E≃ᵐ E) (μ : Measure E) (X K : Set E)
    (basis : OrthonormalBasis (Fin d) ℝ E) (o : E) (h : ℝ) (j : Fin d→ℤ)
    (hclass : ∀ᵐ x ∂μ,x∈K) :
    shellGraphCellMeasure S F μ (nearShellCell basis o h (X∩K) j)=
      shellGraphCellMeasure S F μ (nearShellCell basis o h X j) := by
  have HH : μ.restrict (nearShellCell basis o h (X∩K) j)=
      μ.restrict (nearShellCell basis o h X j) := by
    apply Measure.restrict_congr_set
    filter_upwards [hclass] with x hx
    change ((x∈X∩K) ∧ nearShellAddress basis o h x=j)=
      ((x∈X) ∧ nearShellAddress basis o h x=j)
    simp [hx]
  unfold shellGraphCellMeasure
  rw [HH]
end
end Falconer
