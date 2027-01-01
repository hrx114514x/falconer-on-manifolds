import Falconer.SmoothPatchTransverseSpectralData
open Set MeasureTheory Filter
open scoped ENNReal
namespace Falconer
/-- Fractional positive cutoffs that equal one on the retained
pairs inherit the genuine weighted pushforward loss. -/
theorem smoothPatch_fractional_mask_tv
    {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (m : Measure X) [IsFiniteMeasure m] (F : X → Y) (hF : Measurable F)
    (G : Set X) (hG : MeasurableSet G)
    (b : X → ℝ≥0∞) (hb : Measurable b) (hb1 : ∀ x, b x ≤ 1)
    (hbG : ∀ x ∈ G, b x = 1) [IsFiniteMeasure (m.withDensity b)] :
    let α := m.map F
    let β := (m.withDensity b).map F
    (α.toSignedMeasure - β.toSignedMeasure).totalVariation univ ≤ m Gᶜ := by
  let c : X → ℝ≥0∞ := fun x => 1 - b x
  have hc : Measurable c := measurable_const.sub hb
  have hc1 : ∀ x, c x ≤ 1 := fun _ => tsub_le_self
  let mb := m.withDensity b
  let mc := m.withDensity c
  have hmb : mb ≤ m := by
    rw [←withDensity_one (μ := m)]
    exact withDensity_mono (Eventually.of_forall hb1)
  have hmc : mc ≤ m.restrict Gᶜ := by
    rw [←withDensity_indicator_one hG.compl]
    apply withDensity_mono
    apply Eventually.of_forall
    intro x
    by_cases hx : x∈G
    · simp [c,hbG x hx,hx]
    · simpa [hx] using hc1 x
  haveI : IsFiniteMeasure mb := isFiniteMeasure_of_le _ hmb
  haveI : IsFiniteMeasure mc := isFiniteMeasure_of_le _ (hmc.trans Measure.restrict_le_self)
  let α := m.map F
  let β := mb.map F
  let γ := mc.map F
  haveI : IsFiniteMeasure α := Measure.isFiniteMeasure_map _ _
  haveI : IsFiniteMeasure β := Measure.isFiniteMeasure_map _ _
  haveI : IsFiniteMeasure γ := Measure.isFiniteMeasure_map _ _
  have hsum : mb + mc = m := by
    change m.withDensity b + m.withDensity c = m
    rw [← withDensity_add_left hb]
    have he : b+c = fun _ => 1 := by
      funext x
      exact add_tsub_cancel_of_le (hb1 x)
    rw [he]
    exact withDensity_one (μ := m)
  have hmap : β+γ = α := by
    change mb.map F + mc.map F = m.map F
    rw [←Measure.map_add _ _ hF,hsum]
  have hdiff : α.toSignedMeasure-β.toSignedMeasure = γ.toSignedMeasure := by
    have hsig : α.toSignedMeasure = (β+γ).toSignedMeasure := by
      ext t ht
      rw [Measure.toSignedMeasure_apply_measurable ht,Measure.toSignedMeasure_apply_measurable ht,hmap]
    rw [hsig,Measure.toSignedMeasure_add]
    abel
  change (α.toSignedMeasure-β.toSignedMeasure).totalVariation univ ≤ _
  rw [hdiff,smoothPatch_positive_totalVariation]
  change mc.map F univ ≤ _
  rw [Measure.map_apply hF MeasurableSet.univ,preimage_univ]
  exact (hmc univ).trans_eq (by rw [Measure.restrict_apply MeasurableSet.univ,univ_inter])
end Falconer
