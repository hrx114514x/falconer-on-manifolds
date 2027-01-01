import Falconer.Frostman
import Mathlib.Topology.MetricSpace.HausdorffDimension
import Mathlib.MeasureTheory.Measure.Hausdorff
import Mathlib.Tactic

/-! Frostman-nullity of lower-dimensional smooth patches.
This connects the original ball-growth hypothesis to genuine Hausdorff
measure, including the zero-diameter case, not a hypothesized patch bound. -/
open Set MeasureTheory
open scoped ENNReal NNReal
namespace Falconer

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]

theorem FrostmanBound.absolutelyContinuous_hausdorff {μ : Measure X}
    {s : ℝ} (h : FrostmanBound μ s) (hs : 0 < s) :
    μ ≪ μH[s] := by
  haveI : NoAtoms μ := h.noAtoms hs
  obtain ⟨C,hC,hball⟩ := h
  let K := ENNReal.ofReal (C+1)
  have hK0 : K ≠ 0 := by simp [K, ENNReal.ofReal_eq_zero]; linarith
  have hKt : K ≠ ⊤ := ENNReal.ofReal_ne_top
  have hb : ∀ A : Set X, EMetric.diam A ≤ 1 →
      μ A ≤ K * (EMetric.diam A)^s := by
    intro A hA
    have ht : EMetric.diam A ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top hA
    by_cases hempty : A.Nonempty
    · obtain ⟨x,hx⟩ := hempty
      by_cases hzero : EMetric.diam A = 0
      · have hsub : A ⊆ {x} := by
          intro y hy
          have hdist := EMetric.edist_le_diam_of_mem hy hx
          rw [hzero, nonpos_iff_eq_zero, edist_eq_zero] at hdist
          exact hdist
        exact (measure_mono hsub).trans (by simp)
      · let r := (EMetric.diam A).toReal
        have hr : 0 < r := ENNReal.toReal_pos hzero ht
        have hsub : A ⊆ Metric.closedBall x r := by
          intro y hy
          apply Metric.mem_closedBall.mpr
          have he := EMetric.edist_le_diam_of_mem hy hx
          exact (ENNReal.ofReal_le_iff_le_toReal ht).mp (by rwa [← edist_dist])
        calc
          μ A ≤ μ (Metric.closedBall x r) := measure_mono hsub
          _ ≤ ENNReal.ofReal (C * r^s) := hball x r hr
          _ ≤ ENNReal.ofReal ((C+1)*r^s) := ENNReal.ofReal_le_ofReal (by gcongr; linarith)
          _ = K*(EMetric.diam A)^s := by
            rw [ENNReal.ofReal_mul (by positivity : 0 ≤ C+1)]
            rw [← ENNReal.ofReal_rpow_of_nonneg hr.le hs.le]
            simp [r, K, ENNReal.ofReal_toReal ht]
    · rw [not_nonempty_iff_eq_empty.mp hempty, measure_empty]; positivity
  have hd : K⁻¹ • μ ≤ μH[s] := by
    apply Measure.le_hausdorffMeasure s _ 1 (by norm_num)
    intro A hA
    rw [Measure.smul_apply, smul_eq_mul]
    calc
      _ ≤ K⁻¹ * (K * (EMetric.diam A)^s) := mul_le_mul_left' (hb A hA) _
      _ = _ := ENNReal.inv_mul_cancel_left hK0 hKt
  have hh := Measure.absolutelyContinuous_of_le hd
  intro A hA
  have h0 := hh hA
  rw [Measure.smul_apply, smul_eq_mul, mul_eq_zero] at h0
  exact h0.resolve_left (ENNReal.inv_ne_zero.mpr hKt)

/-- Any set strictly below the Frostman exponent in Hausdorff dimension
has zero mass under the original measure. -/
theorem FrostmanBound.null_of_dimH_lt {μ : Measure X} {s : ℝ≥0}
    (h : FrostmanBound μ s) (hs : 0 < s) {A : Set X} (hA : dimH A < s) :
    μ A = 0 :=
  measure_zero_of_dimH_lt (h.absolutelyContinuous_hausdorff (NNReal.coe_pos.mpr hs)) hA

/-- A Lipschitz local patch of strictly lower parameter dimension has zero
mass, with no assumption of patch measure-zero beyond the ball growth law. -/
theorem FrostmanBound.null_lipschitz_patch {μ : Measure X} {s : ℝ≥0}
    (h : FrostmanBound μ s) {m : ℕ} (hm : (m : ℝ≥0) < s)
    {f : (Fin m → ℝ) → X} {U : Set (Fin m → ℝ)} {K : ℝ≥0}
    (hf : LipschitzOnWith K f U) : μ (f '' U) = 0 := by
  apply h.null_of_dimH_lt (zero_le _ |>.trans_lt hm)
  calc
    dimH (f '' U) ≤ dimH U := hf.dimH_image_le
    _ ≤ dimH (univ : Set (Fin m → ℝ)) := dimH_mono (subset_univ _)
    _ = m := Real.dimH_univ_pi_fin m
    _ < (s : ℝ≥0∞) := by exact_mod_cast hm

/-- Smooth patches on a convex collar satisfy the same dimension bound
directly; C¹ suffices.  A compact smaller parameter set is not required. -/
theorem FrostmanBound.null_smooth_patch {d m : ℕ} {μ : Measure (Fin d → ℝ)}
    {s : ℝ≥0} (h : FrostmanBound μ s) (hm : (m : ℝ≥0) < s)
    {f : (Fin m → ℝ) → (Fin d → ℝ)}
    {U V : Set (Fin m → ℝ)} (hU : U ⊆ V) (hV : Convex ℝ V)
    (hf : ContDiffOn ℝ 1 f V) : μ (f '' U) = 0 := by
  apply h.null_of_dimH_lt (zero_le _ |>.trans_lt hm)
  calc
    dimH (f '' U) ≤ dimH U := hf.dimH_image_le hV hU
    _ ≤ dimH (univ : Set (Fin m → ℝ)) := dimH_mono (subset_univ _)
    _ = m := Real.dimH_univ_pi_fin m
    _ < (s : ℝ≥0∞) := by exact_mod_cast hm

/-- A countable cover of an unequal-tangent locus by lower-dimensional
smooth local parametrizations is null for the original Frostman law.
Constructing these actual local parametrizations is the geometric input. -/
theorem FrostmanBound.null_countable_smooth_patch_cover {d m : ℕ}
    {μ : Measure (Fin d → ℝ)} {s : ℝ≥0}
    (h : FrostmanBound μ s) (hm : (m : ℝ≥0) < s)
    {T : Set (Fin d → ℝ)}
    (f : ℕ → (Fin m → ℝ) → (Fin d → ℝ))
    (U V : ℕ → Set (Fin m → ℝ))
    (hU : ∀ n, U n ⊆ V n) (hV : ∀ n, Convex ℝ (V n))
    (hf : ∀ n, ContDiffOn ℝ 1 (f n) (V n))
    (hT : T ⊆ ⋃ n, f n '' U n) : μ T = 0 := by
  exact le_antisymm ((measure_mono hT).trans_eq
    (measure_iUnion_null (fun n => h.null_smooth_patch hm (hU n) (hV n) (hf n)))) (zero_le _)

end Falconer
