import Falconer.TranslatedBinCollision
import Falconer.LowPositiveKernel
import Falconer.LowBandCollision
import Falconer.LowFixedCutoff

/-! Positive tested distance measures are dominated before applying
the nonnegative squared-sinc majorant. A mask plateau is sufficient;
no derivative of the test indicator and no density of the distance
law is needed. -/
open MeasureTheory Set
open scoped ENNReal Interval
namespace Falconer
noncomputable section

variable {X : Type*} [MeasurableSpace X]

theorem tested_measure_le_weighted
    (μ : Measure X) {S : Set X} (hS : MeasurableSet S)
    (w : X → ℝ≥0∞) (hw : ∀ x ∈ S, 1 ≤ w x) :
    μ.restrict S ≤ μ.withDensity w := by
  rw [← withDensity_indicator_one hS]
  apply withDensity_mono
  exact Filter.Eventually.of_forall fun x => by
    by_cases hx : x ∈ S
    · rw [indicator_of_mem hx]; exact hw x hx
    · simp [hx]

theorem finite_measure_prod_monotone
    {Y : Type*} [MeasurableSpace Y] {μ μ' : Measure X} {ν ν' : Measure Y}
    [SFinite ν] [SFinite ν'] (hμ : μ ≤ μ') (hν : ν ≤ ν') :
    μ.prod ν ≤ μ'.prod ν' := by
  apply Measure.le_iff.mpr
  intro A hA
  rw [Measure.prod_apply hA,Measure.prod_apply hA]
  exact lintegral_mono' hμ (fun x => hν _)

theorem tested_distance_collision_le_weighted
    (μ : Measure X) {S : Set X} (hS : MeasurableSet S)
    (w : X → ℝ≥0∞) (hw : ∀ x ∈ S, 1 ≤ w x)
    [IsFiniteMeasure μ] [IsFiniteMeasure (μ.withDensity w)]
    (D : X → ℝ) (hD : Measurable D) (ε C : ℝ) :
    (((μ.restrict S).map D).prod ((μ.restrict S).map D))
      (TranslatedBinCollision.collision ε C 0) ≤
    (((μ.withDensity w).map D).prod ((μ.withDensity w).map D))
      (TranslatedBinCollision.collision ε C 0) := by
  have H := Measure.map_mono (tested_measure_le_weighted μ hS w hw) hD
  exact (finite_measure_prod_monotone H H) _

/-- Positivity of the weighted distance measure turns the tested
collision into a majorized radial Fourier energy at the same scale.
The normalizer stays outside and is not changed by this comparison. -/
theorem tested_distance_low_energy
    (μ : Measure X) {S : Set X} (hS : MeasurableSet S)
    (w : X → ℝ≥0∞) (hw : ∀ x ∈ S, 1 ≤ w x)
    [IsFiniteMeasure μ] [IsFiniteMeasure (μ.withDensity w)]
    (D : X → ℝ) (hD : Measurable D) :
    Measure.map D (μ.restrict S) ≤ Measure.map D (μ.withDensity w) :=
  Measure.map_mono (tested_measure_le_weighted μ hS w hw) hD

/-- The actual positive tested collision is bounded by the low
band energy of the weighted original distance law. The same model
mass may be placed outside both sides without alteration. -/
theorem tested_positive_collision_low_band
    (μ : Measure X) {S : Set X} (hS : MeasurableSet S)
    (w : X → ℝ≥0∞) (hw : ∀ x ∈ S, 1 ≤ w x)
    [IsFiniteMeasure μ] [IsFiniteMeasure (μ.withDensity w)]
    (D : X → ℝ) (hD : Measurable D) (t : ℕ) :
    ENNReal.ofReal ((2/Real.pi)^2) * ((μ.restrict S).prod (μ.restrict S))
      {p : X × X | |D p.1-D p.2| ≤ ((2:ℝ)^t)⁻¹} ≤
    ENNReal.ofReal ((2/(2:ℝ)^t) * ∫ r in (0:ℝ)..(2:ℝ)^t,
      lowDistanceEnergy (μ.withDensity w) D r) := by
  have H := tested_measure_le_weighted μ hS w hw
  exact (mul_le_mul_left' ((finite_measure_prod_monotone H H) _) _).trans
    (dyadic_lowDistance_collision_energy (μ.withDensity w) D hD t)

/-- The fixed low-band cutoff exists. Thus the low shell kernel
bound has an absolute finite constant and no extra scale loss
besides the exact radial B factor for the same distance law. -/
theorem lowDistanceEnergy_actual_kernel_collision :
    ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ {Y : Type*} [MeasurableSpace Y]
      (μ : Measure Y) [IsFiniteMeasure μ] (u : Y → ℝ) (hu : Measurable u)
      (B : ℝ), 0 < B →
      ENNReal.ofReal (∫ r in (0:ℝ)..B,
        lowDistanceEnergy μ (fun x => 2*Real.pi*u x) r) ≤
      ENNReal.ofReal B*C*(μ.prod μ) {p : Y × Y | |u p.1-u p.2| ≤ B⁻¹} := by
  obtain ⟨χ,hi,h₀,h₁⟩ := exists_lowFixedCutoff
  exact lowDistanceEnergy_kernel_collision χ hi h₀ h₁

end
end Falconer
