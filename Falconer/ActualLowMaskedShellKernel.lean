import Falconer.PositiveStateMeasure
open Set MeasureTheory Filter
open scoped ENNReal Interval BigOperators
namespace Falconer
noncomputable section
/-- Two positive factors under a fixed model scaling give exactly its
square in the product collision measure. -/
theorem low_scaled_product_apply {X : Type*} [MeasurableSpace X]
    (m : Measure X) [IsFiniteMeasure m] (W : ℝ≥0∞) (hW : W<⊤)
    (E : Set (X×X)) (hE : MeasurableSet E) :
    ((W • m).prod (W • m)) E = W^2*(m.prod m) E := by
  letI : IsFiniteMeasure (W • m) := ⟨by
    rw [Measure.smul_apply]
    exact ENNReal.mul_lt_top hW (measure_lt_top _ _)⟩
  rw [Measure.prod_apply hE,Measure.prod_apply hE]
  simp_rw [Measure.smul_apply,smul_eq_mul]
  rw [lintegral_smul_measure,smul_eq_mul,lintegral_const_mul _ (measurable_measure_prodMk_left hE)]
  ring
/-- Positive weighted shell after a full-list mask. The same original
coarse tested law controls it, with the exact squared model weight
and no radial power loss other than B. -/
theorem actual_low_masked_shell_kernel :
    ∃ C : ℝ≥0∞, C<⊤ ∧ ∀ {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] (D : X→ℝ) (hD : Measurable D)
    (H : Set X) (hH : MeasurableSet H) (w : X→ℝ≥0∞) (W : ℝ≥0∞) (hW : W<⊤)
    (hw : ∀ᵐ x ∂μ,w x≤H.indicator (fun _=>W) x)
    (L B : ℝ) (hL : 0≤L) (hLB : L≤B) (hB : 0 < B),
    let law := (μ.restrict H).map D
    ENNReal.ofReal (∫ r in L..B,lowDistanceEnergy (μ.withDensity w) D r) ≤
      ENNReal.ofReal B*C*W^2*
      (law.prod law) (TranslatedBinCollision.collision B⁻¹ (2*Real.pi) 0) := by
  obtain ⟨C,hC,HC⟩ := lowDistanceEnergy_actual_kernel_collision
  refine ⟨C,hC,?_⟩
  intro X inst μ iμ D hD H hH w W hW hw L B hL hLB hB
  let m := μ.restrict H
  let mw := μ.withDensity w
  have hm : mw ≤ W • m := by
    change μ.withDensity w ≤ W • μ.restrict H
    rw [← withDensity_const,←withDensity_indicator hH]
    exact withDensity_mono hw
  haveI : IsFiniteMeasure (W • m) := ⟨by rw [Measure.smul_apply]; exact ENNReal.mul_lt_top hW (measure_lt_top _ _)⟩
  haveI : IsFiniteMeasure mw := isFiniteMeasure_of_le _ hm
  let u := fun x => D x/(2*Real.pi)
  have hu : Measurable u := hD.div_const _
  have hp : 0 < 2*Real.pi := by positivity
  have huD : (fun x => 2*Real.pi*u x) = D := by
    funext x
    simp only [u]
    field_simp
  have hmono : (∫ r in L..B,lowDistanceEnergy mw D r) ≤ ∫ r in (0:ℝ)..B,lowDistanceEnergy mw D r := by
    apply intervalIntegral.integral_mono_interval hL hLB le_rfl
      (Eventually.of_forall (lowDistanceEnergy_nonneg mw D))
      ((continuous_lowDistanceEnergy mw D hD).intervalIntegrable _ _)
  have hk := HC mw u hu B hB
  rw [huD] at hk
  let E := {p : X×X | |u p.1-u p.2|≤B⁻¹}
  have hE : MeasurableSet E := measurableSet_le
    (continuous_abs.measurable.comp ((hu.comp measurable_fst).sub (hu.comp measurable_snd))) measurable_const
  have hprod : (mw.prod mw) E ≤ W^2*(m.prod m) E := by
    refine ((finite_measure_prod_monotone hm hm) E).trans_eq (low_scaled_product_apply m W hW E hE)
  have he : E = Prod.map D D ⁻¹' TranslatedBinCollision.collision B⁻¹ (2*Real.pi) 0 := by
    ext p
    simp only [E,mem_setOf_eq,mem_preimage,TranslatedBinCollision.collision,Prod.map_apply,sub_zero]
    dsimp [u]
    rw [←sub_div,abs_div,abs_of_pos hp,div_le_iff₀ hp]
    rw [mul_comm B⁻¹]
  have hcoll : (m.prod m) E =
      ((m.map D).prod (m.map D)) (TranslatedBinCollision.collision B⁻¹ (2*Real.pi) 0) := by
    rw [he]
    have hh := Measure.map_prod_map m m hD hD
    rw [hh]
    exact (Measure.map_apply (hD.prodMap hD) (TranslatedBinCollision.measurableSet_collision B⁻¹ (2*Real.pi) 0)).symm
  change ENNReal.ofReal (∫ r in L..B, lowDistanceEnergy mw D r) ≤ _
  exact (ENNReal.ofReal_le_ofReal hmono).trans (hk.trans (by
    change ENNReal.ofReal B*C*(mw.prod mw) E ≤ _
    rw [mul_assoc,←hcoll,←mul_assoc]
    simpa only [mul_assoc] using mul_le_mul_left' hprod (ENNReal.ofReal B*C)))
end
end Falconer
