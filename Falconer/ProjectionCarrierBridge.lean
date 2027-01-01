import Falconer.ProjectionDirectionMean
import Mathlib.Analysis.InnerProductSpace.Basic

/-! The same spatial probability is used for the real projection test
and its ambient Fourier carrier. Continuity and compact-band
integrability need no Frostman hypothesis. -/
open Set MeasureTheory Filter
open scoped ENNReal InnerProductSpace BigOperators
namespace Falconer
set_option maxHeartbeats 1000000
noncomputable section

theorem projectionRealEnergy_continuous {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] (u : X → ℝ) (hu : Measurable u) :
    Continuous (projectionRealEnergy μ u) := by
  have hc : Continuous fun r : ℝ => ∫ x, Real.cos (r*u x) ∂μ := by
    apply continuous_of_dominated (bound := fun _ => (1:ℝ))
    · intro r
      exact (Real.continuous_cos.measurable.comp (measurable_const.mul hu)).aestronglyMeasurable
    · intro r
      exact Eventually.of_forall fun x => Real.abs_cos_le_one _
    · exact integrable_const _
    · exact Eventually.of_forall fun x => Real.continuous_cos.comp (continuous_id.mul continuous_const)
  have hs : Continuous fun r : ℝ => ∫ x, Real.sin (r*u x) ∂μ := by
    apply continuous_of_dominated (bound := fun _ => (1:ℝ))
    · intro r
      exact (Real.continuous_sin.measurable.comp (measurable_const.mul hu)).aestronglyMeasurable
    · intro r
      exact Eventually.of_forall fun x => Real.abs_sin_le_one _
    · exact integrable_const _
    · exact Eventually.of_forall fun x => Real.continuous_sin.comp (continuous_id.mul continuous_const)
  exact (hc.pow 2).add (hs.pow 2)

theorem projectionRealEnergy_intervalIntegrable {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] (u : X → ℝ) (hu : Measurable u)
    (a b : ℝ) : IntervalIntegrable (projectionRealEnergy μ u) volume a b :=
  (projectionRealEnergy_continuous μ u hu).intervalIntegrable a b

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {Ω : Type*} [MeasurableSpace Ω]

def projectionCarrier (μ : Measure E) (v : E) : ℝ≥0∞ :=
  ENNReal.ofReal (projectionRealEnergy μ (fun z => ⟪v,z⟫_ℝ) 1)

theorem projectionCarrier_radial (μ : Measure E) (v : E) (r : ℝ) :
    projectionCarrier μ (r • v) =
      ENNReal.ofReal (projectionRealEnergy μ (fun z => ⟪v,z⟫_ℝ) r) := by
  simp [projectionCarrier,projectionRealEnergy,real_inner_smul_left]

theorem projectionCarrier_le_one (μ : Measure E) [IsProbabilityMeasure μ] (v : E) :
    projectionCarrier μ v ≤ 1 := by
  rw [← ENNReal.ofReal_one]
  apply ENNReal.ofReal_le_ofReal
  have h := projectionRealEnergy_le_mass_sq μ (fun z => ⟪v,z⟫_ℝ)
    (continuous_const.inner continuous_id).measurable 1
  simpa [Measure.real] using h

theorem projectionCarrier_continuous (μ : Measure E) [IsFiniteMeasure μ] :
    Continuous fun v => projectionRealEnergy μ (fun z : E => ⟪v,z⟫_ℝ) 1 := by
  have hc : Continuous fun v : E => ∫ z : E, Real.cos ⟪v,z⟫_ℝ ∂μ := by
    apply continuous_of_dominated (bound := fun _ => (1:ℝ))
    · intro v
      exact (Real.continuous_cos.measurable.comp (continuous_const.inner continuous_id).measurable).aestronglyMeasurable
    · exact fun _ => Eventually.of_forall fun _ => Real.abs_cos_le_one _
    · exact integrable_const _
    · exact Eventually.of_forall fun _ => Real.continuous_cos.comp (continuous_id.inner continuous_const)
  have hs : Continuous fun v : E => ∫ z : E, Real.sin ⟪v,z⟫_ℝ ∂μ := by
    apply continuous_of_dominated (bound := fun _ => (1:ℝ))
    · intro v
      exact (Real.continuous_sin.measurable.comp (continuous_const.inner continuous_id).measurable).aestronglyMeasurable
    · exact fun _ => Eventually.of_forall fun _ => Real.abs_sin_le_one _
    · exact integrable_const _
    · exact Eventually.of_forall fun _ => Real.continuous_sin.comp (continuous_id.inner continuous_const)
  simpa [projectionRealEnergy] using (hc.pow 2).add (hs.pow 2)

theorem projectionCarrier_measurable [SecondCountableTopology E]
    (μ : Measure E) [IsFiniteMeasure μ] : Measurable (projectionCarrier μ) :=
  (projectionCarrier_continuous μ).measurable.ennreal_ofReal

/-- Measurable actual projected direction field, using the original
conditional measure without any direction-dependent rescaling. -/
theorem projectionCarrier_direction_measurable [SecondCountableTopology E]
    (v : Ω → E) (hv : Measurable v) :
    Measurable (fun p : Ω × E => ⟪v p.1,p.2⟫_ℝ) :=
  (continuous_fst.inner continuous_snd).measurable.comp
    ((hv.comp measurable_fst).prodMk measurable_snd)

theorem projectionCarrier_scaled_direction_measurable
    (v : Ω → E) (hv : Measurable v) :
    Measurable (fun p : Ω × ℝ => p.2 • v p.1) :=
  measurable_snd.smul (hv.comp measurable_fst)

/-- Actual normalized projection Markov bound from the half-open
radial annular Fourier budget. The near frequency contribution uses
the exact same carrier and needs no cap bound. -/
theorem projectionCarrier_actual_bad_bound [SecondCountableTopology E]
    (ν : Measure Ω) [IsFiniteMeasure ν] (μ : Measure E) [IsProbabilityMeasure μ]
    (v : Ω → E) (hv : Measurable v) (c : Ω → ℝ) (hc : Measurable c)
    {a w H : ℝ} (ha : 0 < a) (hcn : ∀ ω, a ≤ |c ω|)
    (hH : 0 < H) (hw : H * (w/a) ≤ Real.pi/2)
    (N : ℕ) (hN : 2*H ≤ (2:ℝ)^N)
    (A T : ℝ≥0∞)
    (hs : ∀ j ∈ Finset.range N, (∫⁻ x, projectionCarrier μ x
      ∂((ν.prod (volume.restrict (Ioc (min ((2:ℝ)^j) (2*H))
      (min (2^(j+1)) (2*H))))).map (fun p : Ω × ℝ => p.2 • v p.1))) ≤ A) :
    ENNReal.ofReal ((2/Real.pi)^2) * T *
      ν {ω | T < (μ.prod μ) {p : E × E | |c ω*(⟪v ω,p.1⟫_ℝ-⟪v ω,p.2⟫_ℝ)| ≤ w}} ≤
      ENNReal.ofReal H⁻¹ * (ν univ + N*A) := by
  let u := fun p : Ω × E => ⟪v p.1,p.2⟫_ℝ
  let g := fun p : Ω × ℝ => p.2 • v p.1
  have hu : Measurable u := projectionCarrier_direction_measurable v hv
  have hg : Measurable g := projectionCarrier_scaled_direction_measurable v hv
  have hi ω := projectionRealEnergy_intervalIntegrable μ (fun z => u (ω,z))
    (hu.comp (measurable_const.prodMk measurable_id)) 0 (2*H)
  have hmean := projection_direction_mean_normalized ν μ u hu c ha hcn hH hw hi
  have he : ∀ p, projectionCarrier μ (g p) =
      ENNReal.ofReal (projectionRealEnergy μ (fun z => u (p.1,z)) p.2) :=
    fun p => projectionCarrier_radial μ _ _
  simp_rw [← he] at hmean
  rw [← lintegral_map (projectionCarrier_measurable μ) hg] at hmean
  have hbudget := projection_truncated_energy_budget ν g hg (projectionCarrier μ)
    (projectionCarrier_le_one μ) N (by positivity : 0 ≤ 2*H) hN A hs
  have hpay := projection_bad_direction_payment ν μ u hu c hc w T
  calc
    _ = ENNReal.ofReal ((2/Real.pi)^2) *
      (T * ν {ω | T < (μ.prod μ) {p : E × E | |c ω*(u (ω,p.1)-u (ω,p.2))| ≤ w}}) := by
        rw [mul_assoc]
    _ ≤ _ := (mul_le_mul_left' hpay _).trans
      (hmean.trans (mul_le_mul_left' hbudget _))

end
end Falconer
