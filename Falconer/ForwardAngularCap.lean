import Mathlib.MeasureTheory.Measure.Map
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.Topology.MetricSpace.Isometry
import Mathlib.Topology.MetricSpace.Lipschitz

/-! An angular cap pulls back into a direction cap through a forward Lipschitz
direction map. No injectivity, surjectivity, or measurable inverse is needed. -/

open Set Metric MeasureTheory

namespace Falconer

variable {X A D : Type*}
  [PseudoMetricSpace A] [PseudoMetricSpace D]

/-- Forward Lipschitz control on the permitted angles is enough. The
incidence relation is only required on the subset of endpoints being tested. -/
theorem angularCap_subset_directionCap {S : Set X} {U : Set A}
    {w : X → A} {dir : X → D} {T : A → D} {L : NNReal}
    (hT : LipschitzOnWith L T U)
    (hw : MapsTo w S U) (hdir : ∀ x ∈ S, dir x = T (w x))
    {a : A} (ha : a ∈ U) (δ : ℝ) :
    S ∩ w ⁻¹' closedBall a δ ⊆ dir ⁻¹' closedBall (T a) ((L : ℝ) * δ) := by
  rintro x ⟨hx,hcap⟩
  change dist (dir x) (T a) ≤ (L : ℝ) * δ
  rw [hdir x hx]
  exact (hT.dist_le_mul (w x) (hw hx) a ha).trans
    (mul_le_mul_of_nonneg_left (mem_closedBall.mp hcap) L.coe_nonneg)

/-- Test arbitrary endpoint subsets against a bound for the pushforward
direction measure. Only the direction function must be measurable. -/
theorem measure_angularCap_le_directionCap [MeasurableSpace X] [MeasurableSpace D] [BorelSpace D]
    (μ : Measure X) {S : Set X} {U : Set A} {w : X → A}
    {dir : X → D} (hmdir : Measurable dir) {T : A → D} {L : NNReal}
    (hT : LipschitzOnWith L T U)
    (hw : MapsTo w S U) (hdir : ∀ x ∈ S, dir x = T (w x))
    {a : A} (ha : a ∈ U) (δ : ℝ) :
    μ (S ∩ w ⁻¹' closedBall a δ) ≤
      (Measure.map dir μ) (closedBall (T a) ((L : ℝ) * δ)) := by
  rw [Measure.map_apply hmdir isClosed_closedBall.measurableSet]
  exact measure_mono (angularCap_subset_directionCap hT hw hdir ha δ)

/-- Reversing direction at the other endpoint preserves the same radius
whenever reversal is an isometry, e.g. negation on a normed vector space. -/
theorem angularCap_subset_reversedDirectionCap {S : Set X} {U : Set A}
    {w : X → A} {dir : X → D} {T : A → D} {L : NNReal}
    {rev : D → D} (hrev : Isometry rev)
    (hT : LipschitzOnWith L T U)
    (hw : MapsTo w S U) (hdir : ∀ x ∈ S, dir x = rev (T (w x)))
    {a : A} (ha : a ∈ U) (δ : ℝ) :
    S ∩ w ⁻¹' closedBall a δ ⊆ dir ⁻¹' closedBall (rev (T a)) ((L : ℝ) * δ) := by
  rintro x ⟨hx,hcap⟩
  change dist (dir x) (rev (T a)) ≤ (L : ℝ) * δ
  rw [hdir x hx, hrev.dist_eq]
  exact (hT.dist_le_mul (w x) (hw hx) a ha).trans
    (mul_le_mul_of_nonneg_left (mem_closedBall.mp hcap) L.coe_nonneg)

/-- Forward cap bounds remain valid at the reversed endpoint without any
measure invariance assumption: the test center is reversed instead. -/
theorem measure_angularCap_le_reversedDirectionCap [MeasurableSpace X] [MeasurableSpace D] [BorelSpace D]
    (μ : Measure X) {S : Set X} {U : Set A} {w : X → A}
    {dir : X → D} (hmdir : Measurable dir) {T : A → D} {L : NNReal}
    {rev : D → D} (hrev : Isometry rev)
    (hT : LipschitzOnWith L T U)
    (hw : MapsTo w S U) (hdir : ∀ x ∈ S, dir x = rev (T (w x)))
    {a : A} (ha : a ∈ U) (δ : ℝ) :
    μ (S ∩ w ⁻¹' closedBall a δ) ≤
      (Measure.map dir μ) (closedBall (rev (T a)) ((L : ℝ) * δ)) := by
  rw [Measure.map_apply hmdir isClosed_closedBall.measurableSet]
  exact measure_mono (angularCap_subset_reversedDirectionCap hrev hT hw hdir ha δ)

end Falconer
