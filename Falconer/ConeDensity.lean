import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.Analysis.InnerProductSpace.Calculus

open Set MeasureTheory MeasureTheory.Measure intervalIntegral
open scoped ENNReal Pointwise

namespace Falconer

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Under axial coordinates the transverse component is scaled by the
positive axial height before re-entering the cone. -/
def axialCone (A : Set E) (h : E → ℝ) : Set (ℝ × E) :=
  {p | 0 < p.1 ∧ p.1⁻¹ • p.2 ∈ A ∧ p.1 < h (p.1⁻¹ • p.2)}

theorem measurableSet_axialCone {A : Set E} (hA : MeasurableSet A) {h : E → ℝ}
    (hh : Measurable h) : MeasurableSet (axialCone A h) := by
  have hm : Measurable (fun p : ℝ × E => p.1⁻¹ • p.2) :=
    measurable_fst.inv.smul measurable_snd
  exact (measurableSet_lt measurable_const measurable_fst).inter
    ((hm hA).inter (measurableSet_lt measurable_fst (hh.comp hm)))

private theorem lintegral_pow_Ioo (n : ℕ) {b : ℝ} (hb : 0 ≤ b) :
    ∫⁻ r in Ioo 0 b, ENNReal.ofReal (r^n) ∂volume =
      ENNReal.ofReal (b^(n+1) / (n+1)) := by
  rw [restrict_congr_set Ioo_ae_eq_Ioc,
    ← ofReal_integral_eq_lintegral_ofReal (intervalIntegrable_pow _).1, ← integral_of_le hb]
  · simp
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    exact pow_nonneg hr.1.le _

/-- Tonelli and transverse Haar scaling compute the volume of an axial cone
with measurable, nonnegative upper radius. -/
theorem prod_measure_axialCone (μ : Measure E) [μ.IsAddHaarMeasure]
    {A : Set E} (hA : MeasurableSet A) {h : E → ℝ} (hh : Measurable h)
    (hh₀ : ∀ z, 0 ≤ h z) :
    (volume.prod μ) (axialCone A h) =
      ∫⁻ z in A, ENNReal.ofReal
        (h z ^ (Module.finrank ℝ E + 1) / (Module.finrank ℝ E + 1)) ∂μ := by
  let n := Module.finrank ℝ E
  let K : Set (ℝ × E) := {p | p.2 ∈ A ∧ p.1 ∈ Ioo 0 (h p.2)}
  let F : ℝ × E → ℝ≥0∞ := K.indicator (fun p => ENNReal.ofReal (p.1 ^ n))
  have hK : MeasurableSet K := (measurable_snd hA).inter
    ((measurableSet_lt measurable_const measurable_fst).inter
      (measurableSet_lt measurable_fst (hh.comp measurable_snd)))
  have hF : Measurable F := ((measurable_fst.pow_const n).ennreal_ofReal).indicator hK
  rw [Measure.prod_apply (measurableSet_axialCone hA hh)]
  calc
    _ = ∫⁻ r, ∫⁻ z, F (r,z) ∂μ ∂volume := by
      apply lintegral_congr
      intro r
      let B : Set E := {z | (r,z) ∈ K}
      have hB : MeasurableSet B := (measurable_const.prodMk measurable_id) hK
      have hf : (fun z => F (r,z)) = B.indicator (fun _ => ENNReal.ofReal (r^n)) := by
        funext z; by_cases hz : z ∈ B
        · have hk : (r,z) ∈ K := hz
          simp [F, hk, indicator_of_mem hz]
        · have hk : (r,z) ∉ K := hz
          simp [F, hk, indicator_of_not_mem hz]
      rw [hf, lintegral_indicator_const hB]
      by_cases hr : 0 < r
      · have he : Prod.mk r ⁻¹' axialCone A h = r • B := by
          ext y
          constructor
          · intro hy
            refine ⟨r⁻¹ • y, ⟨hy.2.1, hr,hy.2.2⟩, ?_⟩
            change r • (r⁻¹ • y) = y
            rw [smul_smul,mul_inv_cancel₀ hr.ne',one_smul]
          · rintro ⟨z,hz,rfl⟩
            have hi : r⁻¹ • (r • z) = z := by rw [smul_smul,inv_mul_cancel₀ hr.ne',one_smul]
            exact ⟨hr, by rw [hi]; exact hz.1, by rw [hi]; exact hz.2.2⟩
        rw [he, μ.addHaar_smul_of_nonneg hr.le]
      · have hc : Prod.mk r ⁻¹' axialCone A h = ∅ := by
          apply eq_empty_iff_forall_not_mem.mpr
          exact fun y hy => hr hy.1
        have hc' : B = ∅ := by
          apply eq_empty_iff_forall_not_mem.mpr
          exact fun z hz => hr hz.2.1
        rw [hc,hc']; simp
    _ = ∫⁻ z, ∫⁻ r, F (r,z) ∂volume ∂μ :=
      lintegral_lintegral_swap hF.aemeasurable
    _ = _ := by
      rw [← lintegral_indicator hA]
      apply lintegral_congr
      intro z
      by_cases hz : z ∈ A
      · rw [indicator_of_mem hz]
        have he : (fun r => F (r,z)) = (Ioo 0 (h z)).indicator
            (fun r : ℝ => ENNReal.ofReal (r^n)) := by
          funext r; by_cases hr : r ∈ Ioo 0 (h z)
          · rw [indicator_of_mem hr]
            have hk : (r,z) ∈ K := ⟨hz,hr⟩
            exact indicator_of_mem hk _
          · rw [indicator_of_not_mem hr]
            exact indicator_of_not_mem (fun hp : (r,z) ∈ K => hr hp.2) _
        rw [he, lintegral_indicator measurableSet_Ioo]
        exact lintegral_pow_Ioo n (hh₀ z)
      · rw [indicator_of_not_mem hz]
        have he : (fun r => F (r,z)) = 0 := by
          funext r
          exact indicator_of_not_mem (fun hp : (r,z) ∈ K => hz hp.1) _
        rw [he]
        change (∫⁻ (_ : ℝ), (0 : ℝ≥0∞) ∂volume) = 0
        exact lintegral_zero

end Falconer
