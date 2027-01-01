import Falconer.SmoothPatchFractionalMaskTV

open Set MeasureTheory Filter
open scoped ENNReal symmDiff
namespace Falconer
noncomputable section

/-- Total variation of the difference of two finite positive measures
is bounded by the sum of their original masses, via the actual
Jordan decomposition. -/
theorem charged_signed_diff_tv_le {X : Type*} [MeasurableSpace X]
    (α β : Measure X) [IsFiniteMeasure α] [IsFiniteMeasure β] :
    (α.toSignedMeasure-β.toSignedMeasure).totalVariation univ≤α univ+β univ := by
  let s := α.toSignedMeasure-β.toSignedMeasure
  obtain ⟨P,hP,hpos,hneg,hp,hn⟩ := s.toJordanDecomposition_spec
  change (s.toJordanDecomposition.posPart+s.toJordanDecomposition.negPart) univ≤_
  rw [Measure.add_apply,hp,hn,
    SignedMeasure.toMeasureOfZeroLE_apply _ hpos hP MeasurableSet.univ,
    SignedMeasure.toMeasureOfLEZero_apply _ hneg hP.compl MeasurableSet.univ]
  simp only [Set.univ_inter,Set.inter_univ]
  have hP' : s P≤(α P).toReal := by
    change (α.toSignedMeasure-β.toSignedMeasure) P≤_
    rw [Measure.toSignedMeasure_sub_apply hP]
    unfold Measure.real
    exact sub_le_self _ ENNReal.toReal_nonneg
  have hPc' : -s Pᶜ≤(β Pᶜ).toReal := by
    change -(α.toSignedMeasure-β.toSignedMeasure) Pᶜ≤_
    rw [Measure.toSignedMeasure_sub_apply hP.compl]
    unfold Measure.real
    linarith [ENNReal.toReal_nonneg (a:=α Pᶜ)]
  simp only [← ENNReal.ofReal_coe_nnreal,NNReal.coe_mk]
  exact add_le_add ((ENNReal.ofReal_le_ofReal hP').trans (ENNReal.ofReal_toReal_le.trans (measure_mono (subset_univ _))))
    ((ENNReal.ofReal_le_ofReal hPc').trans (ENNReal.ofReal_toReal_le.trans (measure_mono (subset_univ _))))

/-- Actual changing pair filters and actual fractional smooth masks:
the original weighted distance pushforwards differ in total variation
by the original symmetric-difference mass plus the mask-failure mass,
times the original bounded physical weight. No hard-mask replacement. -/
theorem charged_masked_filter_tv
    {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) [IsFiniteMeasure μ] (D : X→Y) (hD : Measurable D)
    (Γ ΓN G : Set X) (hΓ : MeasurableSet Γ) (hΓN : MeasurableSet ΓN)
    (hG : MeasurableSet G) (hsub : G⊆ΓN)
    (w b : X→ℝ≥0∞) (hw : Measurable w) (hb : Measurable b)
    (W : ℝ≥0∞) (hW : W<⊤) (hwW : ∀ x,w x≤W)
    (hb1 : ∀ x,b x≤1) (hbG : ∀ x∈G,b x=1)
    [IsFiniteMeasure (μ.withDensity (Γ.indicator w))]
    [IsFiniteMeasure (μ.withDensity (ΓN.indicator (fun x=>w x*b x)))] :
    let α := (μ.withDensity (Γ.indicator w)).map D
    let β := (μ.withDensity (ΓN.indicator (fun x=>w x*b x))).map D
    (α.toSignedMeasure-β.toSignedMeasure).totalVariation univ≤
      W*(μ (Γ∆ΓN)+μ (ΓN\G)) := by
  classical
  let a := Γ.indicator w
  let d := ΓN.indicator (fun x=>w x*b x)
  let c := fun x => min (a x) (d x)
  let p := fun x => a x-c x
  let n := fun x => d x-c x
  have ha : Measurable a := hw.indicator hΓ
  have hd : Measurable d := (hw.mul hb).indicator hΓN
  have hc : Measurable c := ha.min hd
  have hp : Measurable p := ha.sub hc
  have hn : Measurable n := hd.sub hc
  have haW : ∀ x,a x≤W := fun x => (indicator_le_self _ _ x).trans (hwW x)
  have hdW : ∀ x,d x≤W := fun x => (indicator_le_self _ _ x).trans
    ((mul_le_of_le_one_right (zero_le _) (hb1 x)).trans (hwW x))
  have hcW : ∀ x,c x≤W := fun x => (min_le_left _ _).trans (haW x)
  have hpW : ∀ x,p x≤W := fun x => tsub_le_self.trans (haW x)
  have hnW : ∀ x,n x≤W := fun x => tsub_le_self.trans (hdW x)
  have finite (f : X→ℝ≥0∞) (hf : ∀ x,f x≤W) : IsFiniteMeasure (μ.withDensity f) := by
    constructor
    rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ]
    exact ((lintegral_mono hf).trans_eq (lintegral_const W)).trans_lt
      (ENNReal.mul_lt_top hW (measure_lt_top _ _))
  letI := finite a haW
  letI := finite d hdW
  letI := finite c hcW
  letI := finite p hpW
  letI := finite n hnW
  let α := (μ.withDensity a).map D
  let β := (μ.withDensity d).map D
  let γ := (μ.withDensity c).map D
  let P := (μ.withDensity p).map D
  let N := (μ.withDensity n).map D
  have hα : γ+P=α := by
    dsimp [γ,P,α]
    rw [← Measure.map_add _ _ hD,← withDensity_add_left hc]
    congr
    funext x
    exact add_tsub_cancel_of_le (min_le_left _ _)
  have hβ : γ+N=β := by
    dsimp [γ,N,β]
    rw [← Measure.map_add _ _ hD,← withDensity_add_left hc]
    congr
    funext x
    exact add_tsub_cancel_of_le (min_le_right _ _)
  have hdiff : α.toSignedMeasure-β.toSignedMeasure=P.toSignedMeasure-N.toSignedMeasure := by
    have haS : α.toSignedMeasure=(γ+P).toSignedMeasure := by
      ext t ht
      rw [Measure.toSignedMeasure_apply_measurable ht,Measure.toSignedMeasure_apply_measurable ht,hα]
    have hbS : β.toSignedMeasure=(γ+N).toSignedMeasure := by
      ext t ht
      rw [Measure.toSignedMeasure_apply_measurable ht,Measure.toSignedMeasure_apply_measurable ht,hβ]
    rw [haS,hbS,Measure.toSignedMeasure_add,Measure.toSignedMeasure_add]
    abel
  have hsum : P univ+N univ≤W*(μ (Γ∆ΓN)+μ (ΓN\G)) := by
    let Bad := (Γ∆ΓN)∪(ΓN\G)
    have hBad : MeasurableSet Bad := (hΓ.symmDiff hΓN).union (hΓN.diff hG)
    have hpoint : ∀ x, p x+n x≤Bad.indicator (fun _=>W) x := by
      intro x
      by_cases hx : x∈Bad
      · rw [indicator_of_mem hx]
        rcases le_total (a x) (d x) with H|H
        · change a x-min (a x) (d x)+(d x-min (a x) (d x))≤W
          rw [min_eq_left H,tsub_self,zero_add]
          simpa only [n,c,min_eq_left H] using hnW x
        · change a x-min (a x) (d x)+(d x-min (a x) (d x))≤W
          rw [min_eq_right H,tsub_self,add_zero]
          simpa only [p,c,min_eq_right H] using hpW x
      · rw [indicator_of_not_mem hx]
        have hEq : a x=d x := by
          by_cases hΓx : x∈Γ
          · have hΓNx : x∈ΓN := by
              by_cases H : x∈ΓN
              · exact H
              · exact (hx (Or.inl (Or.inl ⟨hΓx,H⟩))).elim
            have hGx : x∈G := by
              by_cases H : x∈G
              · exact H
              · exact (hx (Or.inr ⟨hΓNx,H⟩)).elim
            simp [a,d,hΓx,hΓNx,hbG x hGx]
          · have hΓNx : x∉ΓN := by
              intro H
              exact hx (Or.inl (Or.inr ⟨H,hΓx⟩))
            simp [a,d,hΓx,hΓNx]
        simp [p,n,c,hEq]
    calc
      _ = (μ.withDensity (p+n)) univ := by
        dsimp [P,N]
        rw [← Measure.add_apply,← Measure.map_add _ _ hD,←withDensity_add_left hp,
          Measure.map_apply hD MeasurableSet.univ,preimage_univ]
      _ ≤ (W • μ.restrict Bad) univ := by
        rw [←withDensity_const,←withDensity_indicator hBad]
        exact withDensity_mono (Eventually.of_forall hpoint) _
      _ ≤ _ := by
        rw [Measure.smul_apply,smul_eq_mul,Measure.restrict_apply MeasurableSet.univ,univ_inter]
        exact mul_le_mul_left' (measure_union_le _ _) _
  change (α.toSignedMeasure-β.toSignedMeasure).totalVariation univ≤_
  rw [hdiff]
  exact (charged_signed_diff_tv_le P N).trans hsum
end
end Falconer
