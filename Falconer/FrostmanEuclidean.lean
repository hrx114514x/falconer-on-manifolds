import Falconer.FrostmanCompactGrid
import Falconer.Frostman
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! Transport a compact coordinate Frostman measure to the Euclidean norm
without worsening its ball-growth constant. -/

open Set MeasureTheory
open scoped ENNReal NNReal

namespace Falconer

theorem exists_frostman_probability_euclidean_of_coordinate {d : ℕ}
    (coord : ∀ {E : Set (Fin d → ℝ)}, IsCompact E → ∀ {s : ℝ≥0}, ↑s < dimH E →
      ∃ μ : ProbabilityMeasure (Fin d → ℝ),
        (μ : Measure (Fin d → ℝ)) Eᶜ = 0 ∧ FrostmanBound (μ : Measure (Fin d → ℝ)) s)
    {E : Set (EuclideanSpace ℝ (Fin d))} (hE : IsCompact E)
    {s : ℝ≥0} (hs : ↑s < dimH E) :
    ∃ μ : ProbabilityMeasure (EuclideanSpace ℝ (Fin d)),
      (μ : Measure (EuclideanSpace ℝ (Fin d))) Eᶜ = 0 ∧
        FrostmanBound (μ : Measure (EuclideanSpace ℝ (Fin d))) s := by
  let e : EuclideanSpace ℝ (Fin d) ≃ (Fin d → ℝ) := WithLp.equiv 2 _
  have hl : LipschitzWith 1 e := PiLp.lipschitzWith_equiv 2 _
  have ha : AntilipschitzWith _ e := PiLp.antilipschitzWith_equiv 2 _
  have hback : Continuous e.symm := by
    apply LipschitzWith.continuous (K := ((Fintype.card (Fin d) : ℝ≥0) ^ (1 / (2:ℝ≥0∞)).toReal))
    intro x y
    simpa using ha (e.symm x) (e.symm y)
  obtain ⟨ν,hν,⟨C,hC,hball⟩⟩ := coord (hE.image hl.continuous)
    (hs.trans_le (ha.le_dimH_image E))
  let hm : AEMeasurable e.symm (ν : Measure (Fin d → ℝ)) := hback.measurable.aemeasurable
  refine ⟨ν.map hm, ?_, C,hC,?_⟩
  · rw [ProbabilityMeasure.map_apply' ν hm hE.isClosed.isOpen_compl.measurableSet]
    have H : (e.symm ⁻¹' Eᶜ) = (e '' E)ᶜ := by
      ext z
      simp only [mem_preimage, mem_compl_iff, mem_image]
      constructor
      · intro h ⟨x,hx,he⟩
        exact h (by simpa [← he] using hx)
      · intro h hx
        exact h ⟨e.symm z,hx,e.apply_symm_apply z⟩
    rwa [H]
  · intro x r hr
    rw [ProbabilityMeasure.map_apply' ν hm Metric.isClosed_closedBall.measurableSet]
    refine (measure_mono ?_).trans (hball (e x) r hr)
    intro z hz
    change dist (e.symm z) x ≤ r at hz
    change dist z (e x) ≤ r
    simpa using (hl.dist_le_mul (e.symm z) x).trans (by simpa using hz)

theorem exists_frostman_probability_compact_euclidean {d : ℕ}
    {E : Set (EuclideanSpace ℝ (Fin d))} (hE : IsCompact E)
    {s : ℝ≥0} (hs : ↑s < dimH E) :
    ∃ μ : ProbabilityMeasure (EuclideanSpace ℝ (Fin d)),
      (μ : Measure (EuclideanSpace ℝ (Fin d))) Eᶜ = 0 ∧
        FrostmanBound (μ : Measure (EuclideanSpace ℝ (Fin d))) s :=
  exists_frostman_probability_euclidean_of_coordinate
    (fun {_} h {_} hdim ↦ exists_frostman_probability_compact_coordinate h hdim) hE hs

end Falconer
