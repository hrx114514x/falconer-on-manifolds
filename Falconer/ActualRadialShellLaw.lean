import Falconer.ProjectionDirectionMean

/-! The true annular radial pushforward for a subprobability direction
law. Its mass, support, and unit-ball estimate all refer to the same
half-open truncated shell. -/
open Set MeasureTheory Metric Filter
open scoped ENNReal
namespace Falconer
noncomputable section
variable {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
  [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]

def actualRadialShellLaw (ν : Measure Ω) (v : Ω → E) (b B : ℝ) : Measure E :=
  (ν.prod (volume.restrict (Ioc b B))).map (fun p : Ω × ℝ => p.2 • v p.1)

theorem actualRadialShellLaw_measurable_map (v : Ω → E) (hv : Measurable v) :
    Measurable (fun p : Ω × ℝ => p.2 • v p.1) :=
  measurable_snd.smul (hv.comp measurable_fst)

theorem actualRadialShellLaw_mass
    (ν : Measure Ω) [SFinite ν] (v : Ω → E) (hv : Measurable v) (b B : ℝ) :
    actualRadialShellLaw ν v b B univ = ν univ * ENNReal.ofReal (B-b) := by
  unfold actualRadialShellLaw
  rw [Measure.map_apply (actualRadialShellLaw_measurable_map v hv) MeasurableSet.univ,
    preimage_univ, ← univ_prod_univ, Measure.prod_prod,
    Measure.restrict_apply MeasurableSet.univ, univ_inter, Real.volume_Ioc]

theorem actualRadialShellLaw_mass_le
    (ν : Measure Ω) [SFinite ν] (v : Ω → E) (hv : Measurable v)
    {b B : ℝ} (hν : ν univ ≤ 1) (hb : 0 ≤ b) (hB : B ≤ 2*b) :
    actualRadialShellLaw ν v b B univ ≤ ENNReal.ofReal b := by
  rw [actualRadialShellLaw_mass ν v hv]
  calc
    _ ≤ 1 * ENNReal.ofReal (B-b) := mul_le_mul_right' hν _
    _ ≤ _ := by rw [one_mul]; exact ENNReal.ofReal_le_ofReal (by linarith)

theorem actualRadialShellLaw_ae_support
    (ν : Measure Ω) [SFinite ν] (v : Ω → E) (hv : Measurable v)
    (hu : ∀ ω, ‖v ω‖ = 1) {b B : ℝ} (hb : 0 ≤ b) (hB : B ≤ 2*b) :
    ∀ᵐ x ∂actualRadialShellLaw ν v b B, ‖x‖ ≤ 2*b := by
  have hg := actualRadialShellLaw_measurable_map v hv
  unfold actualRadialShellLaw
  apply (ae_map_iff hg.aemeasurable
    (measurableSet_le continuous_norm.measurable measurable_const)).mpr
  have h : ∀ᵐ p : Ω × ℝ ∂ν.prod (volume.restrict (Ioc b B)), p.2 ∈ Ioc b B := by
    exact (Measure.ae_prod_iff_ae_ae (measurable_snd measurableSet_Ioc)).mpr (Eventually.of_forall fun ω =>
      ae_restrict_mem measurableSet_Ioc)
  filter_upwards [h] with p hp
  rw [norm_smul,hu, mul_one,Real.norm_eq_abs,abs_of_nonneg (hb.trans hp.1.le)]
  exact hp.2.trans hB

theorem actualRadialShellLaw_unit_ball
    (ν : Measure Ω) [IsFiniteMeasure ν] (v : Ω → E) (hv : Measurable v)
    (hu : ∀ ω, ‖v ω‖ = 1) {b B rmin C S : ℝ} (hb : 0 < b)
    (hC : 1 ≤ C) (hS : 0 ≤ S) (hmin : rmin ≤ 4/b) (hν : ν univ ≤ 1)
    (hcap : ∀ ω r, rmin ≤ r → r ≤ 1 →
      ν (v ⁻¹' closedBall (v ω) r) ≤ ENNReal.ofReal (C*r^S)) (y : E) :
    actualRadialShellLaw ν v b B (closedBall y 1) ≤
      ENNReal.ofReal ((4*C*4^S)*b^(-S)) := by
  let g := fun p : Ω × ℝ => p.2 • v p.1
  have hg := actualRadialShellLaw_measurable_map v hv
  have hdom : actualRadialShellLaw ν v b B ≤
      (ν.prod (volume.restrict (Icc b B))).map g := by
    apply Measure.map_mono _ hg
    rw [← Measure.restrict_univ (μ := ν), Measure.prod_restrict, Measure.prod_restrict]
    exact Measure.restrict_mono_set _ (Set.prod_mono subset_rfl Ioc_subset_Icc_self)
  exact (hdom _).trans (projection_radial_frostman_ball ν v hv hu hb hC hS hmin hν y hg hcap)

theorem actualRadialShellLaw_empty
    (ν : Measure Ω) (v : Ω → E) {b B : ℝ} (h : B ≤ b) :
    actualRadialShellLaw ν v b B = 0 := by
  rw [actualRadialShellLaw,Ioc_eq_empty_of_le h,Measure.restrict_empty,Measure.prod_zero,Measure.map_zero]

/-- Truncation may make a final shell empty. The nonempty case is the
ordinary dyadic lower radius, so no false below-one scale is imposed. -/
theorem actualRadialShellLaw_truncated
    (ν : Measure Ω) (v : Ω → E) (j : ℕ) (L : ℝ) :
    actualRadialShellLaw ν v (min ((2:ℝ)^j) L) (min (2^(j+1)) L) =
      if (2:ℝ)^j ≤ L then actualRadialShellLaw ν v (2^j) (min (2^(j+1)) L)
      else 0 := by
  split_ifs with h
  · rw [min_eq_left h]
  · rw [min_eq_right (le_of_not_ge h)]
    exact actualRadialShellLaw_empty ν v (min_le_right _ _)

end
end Falconer
