import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.Tactic

/-! Plate mass from pair averaging. The gap relation is measurable on
the original labelled pairs. No measurable choice of a reference plane
is used: all reference planes give the same lower bound on outliers. -/
open Set MeasureTheory
open scoped ENNReal
namespace Falconer
namespace PlatePairAverage

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

theorem fibre_bound (μ : Measure X) [IsFiniteMeasure μ]
    (D : Set X) (hD : MeasurableSet D) (B : Set (X × X))
    (hB : MeasurableSet B) (M : ℝ≥0∞) (hMt : M ≠ ⊤)
    (hcluster : ∀ x ∈ D, μ (D \ Prod.mk x ⁻¹' B) ≤ M) :
    μ D ≤ M + ((μ.restrict D).prod (μ.restrict D) B) ^ (1 / (2 : ℝ)) := by
  let ρ := μ.restrict D
  let m := μ D
  let e := (ρ.prod ρ) B
  have hm : m ≠ ⊤ := measure_ne_top _ _
  have he : e ≠ ⊤ := measure_ne_top _ _
  have hρ : ρ univ = m := by simp [ρ,m]
  change m ≤ M + e ^ (1 / (2 : ℝ))
  by_cases h : m ≤ M
  · exact h.trans (le_add_right le_rfl)
  have hpos : M.toReal < m.toReal := (ENNReal.toReal_lt_toReal hMt hm).mpr (lt_of_not_ge h)
  have hgap : ∀ x ∈ D, ENNReal.ofReal (m.toReal - M.toReal) ≤ ρ (Prod.mk x ⁻¹' B) := by
    intro x hx
    have hs : MeasurableSet (Prod.mk x ⁻¹' B) := measurable_prodMk_left hB
    have hsplit : μ D ≤ μ (D \ Prod.mk x ⁻¹' B) + ρ (Prod.mk x ⁻¹' B) := by
      rw [Measure.restrict_apply hs, inter_comm]
      apply (measure_mono (show D ⊆ (D \ Prod.mk x ⁻¹' B) ∪ (D ∩ Prod.mk x ⁻¹' B) by
        intro z hz
        by_cases hz' : z ∈ Prod.mk x ⁻¹' B
        · exact Or.inr ⟨hz,hz'⟩
        · exact Or.inl ⟨hz,hz'⟩)).trans
      exact measure_union_le _ _
    have hb : μ D ≤ M + ρ (Prod.mk x ⁻¹' B) :=
      hsplit.trans (add_le_add_right (hcluster x hx) _)
    have h' := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hMt,measure_ne_top _ _⟩) hb
    rw [ENNReal.toReal_add hMt (measure_ne_top _ _)] at h'
    exact (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)).mpr (by linarith)
  have hprod : ENNReal.ofReal (m.toReal - M.toReal) * m ≤ e := by
    calc
      _ = ∫⁻ _ : X, ENNReal.ofReal (m.toReal - M.toReal) ∂ρ := by rw [lintegral_const,hρ]
      _ ≤ ∫⁻ x, ρ (Prod.mk x ⁻¹' B) ∂ρ := by
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem hD] with x hx using hgap x hx
      _ = e := (Measure.prod_apply hB).symm
  have hmul := ENNReal.toReal_mono he hprod
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (sub_nonneg.mpr hpos.le)] at hmul
  have hreal : m.toReal ≤ M.toReal + Real.sqrt e.toReal := by
    by_contra! hc
    have hd : Real.sqrt e.toReal < m.toReal-M.toReal := by linarith only [hc]
    have hsq := mul_lt_mul_of_pos_left hd (sub_pos.mpr hpos)
    have hsq' := mul_le_mul_of_nonneg_right (le_of_lt hd) (Real.sqrt_nonneg e.toReal)
    have hmM := mul_nonneg (ENNReal.toReal_nonneg (a:=M)) (sub_nonneg.mpr hpos.le)
    nlinarith [Real.sq_sqrt (ENNReal.toReal_nonneg : 0 ≤ e.toReal)]
  have hr : (e ^ (1 / (2 : ℝ))).toReal = Real.sqrt e.toReal := by
    rw [← ENNReal.toReal_rpow, Real.sqrt_eq_rpow]
  apply (ENNReal.toReal_le_toReal hm (ENNReal.add_ne_top.mpr ⟨hMt, by
    exact ENNReal.rpow_ne_top_of_nonneg (by norm_num) he⟩)).mp
  rw [ENNReal.toReal_add hMt (ENNReal.rpow_ne_top_of_nonneg (by norm_num) he),hr]
  exact hreal

/-- Cauchy-Schwarz for the actual measurable pair-gap mass against a
probability law, with no normalizing denominator. -/
theorem sqrt_mean (ν : Measure Y) [IsProbabilityMeasure ν]
    (e : Y → ℝ≥0∞) (he : Measurable e) :
    (∫⁻ y, e y ^ (1 / (2 : ℝ)) ∂ν) ≤ (∫⁻ y, e y ∂ν) ^ (1 / (2 : ℝ)) := by
  have hp : Real.HolderConjugate 2 2 := Real.holderConjugate_iff.mpr (by norm_num)
  let f : Y → ℝ≥0∞ := fun y => e y ^ (1 / (2 : ℝ))
  have hf : Measurable f := he.pow_const _
  have H := ENNReal.lintegral_mul_le_Lp_mul_Lq ν hp hf.aemeasurable (measurable_const (a:=(1:ℝ≥0∞))).aemeasurable
  change (∫⁻ y, f y * 1 ∂ν) ≤ (∫⁻ y, f y ^ (2:ℝ) ∂ν) ^ (1 / (2:ℝ)) *
    (∫⁻ _ : Y, (1:ℝ≥0∞) ^ (2:ℝ) ∂ν) ^ (1 / (2:ℝ)) at H
  have hsq : ∀ y, f y ^ (2:ℝ) = e y := by
    intro y
    dsimp [f]
    rw [← ENNReal.rpow_mul, show (1 / (2:ℝ)) * 2 = 1 by norm_num,ENNReal.rpow_one]
  simpa only [mul_one,hsq,ENNReal.one_rpow,lintegral_const,measure_univ,one_mul] using H

/-- Integrate the actual deleted relation. B is the measurable gap event
on the two removed labels, not a chosen measurable reference plane. -/
theorem original_pair_payment (μ : Measure X) (ν : Measure Y)
    [IsFiniteMeasure μ] [IsProbabilityMeasure ν]
    (D : Set (Y × X)) (hD : MeasurableSet D)
    (B : Set (Y × (X × X))) (hB : MeasurableSet B)
    (M : ℝ≥0∞) (hMt : M ≠ ⊤)
    (hcluster : ∀ y x, x ∈ Prod.mk y ⁻¹' D →
      μ ((Prod.mk y ⁻¹' D) \ Prod.mk x ⁻¹' (Prod.mk y ⁻¹' B)) ≤ M) :
    (ν.prod μ) D ≤ M + ((ν.prod (μ.prod μ))
      (B ∩ (fun p : Y × (X × X) => (p.1,p.2.1)) ⁻¹' D ∩
        (fun p : Y × (X × X) => (p.1,p.2.2)) ⁻¹' D)) ^ (1 / (2:ℝ)) := by
  let C := B ∩ (fun p : Y × (X × X) => (p.1,p.2.1)) ⁻¹' D ∩
        (fun p : Y × (X × X) => (p.1,p.2.2)) ⁻¹' D
  have hC : MeasurableSet C := (hB.inter ((measurable_fst.prodMk measurable_snd.fst) hD)).inter
    ((measurable_fst.prodMk measurable_snd.snd) hD)
  let e := fun y => (μ.prod μ) (Prod.mk y ⁻¹' C)
  have he : Measurable e := measurable_measure_prodMk_left hC
  have hsection : ∀ y, Prod.mk y ⁻¹' C =
      (Prod.mk y ⁻¹' B) ∩ ((Prod.mk y ⁻¹' D) ×ˢ (Prod.mk y ⁻¹' D)) := by
    intro y
    ext p
    simp only [C,mem_preimage,mem_inter_iff,mem_prod]
    tauto
  have hbound : ∀ y, μ (Prod.mk y ⁻¹' D) ≤ M + e y ^ (1 / (2:ℝ)) := by
    intro y
    have hB' : MeasurableSet (Prod.mk y ⁻¹' B) := measurable_prodMk_left hB
    have h := fibre_bound μ (Prod.mk y ⁻¹' D) (measurable_prodMk_left hD)
      (Prod.mk y ⁻¹' B) hB' M hMt (hcluster y)
    rw [Measure.prod_restrict,Measure.restrict_apply hB',← hsection y] at h
    exact h
  rw [Measure.prod_apply hD,show (ν.prod (μ.prod μ)) C = ∫⁻ y, e y ∂ν from Measure.prod_apply hC]
  calc
    _ ≤ ∫⁻ y, M + e y ^ (1 / (2:ℝ)) ∂ν := lintegral_mono hbound
    _ = M + ∫⁻ y, e y ^ (1 / (2:ℝ)) ∂ν := by
      rw [lintegral_add_left measurable_const, lintegral_const,measure_univ,mul_one]
    _ ≤ _ := add_le_add_left (sqrt_mean ν e he) M

/-- Geometry enters only via containment of clustered removed directions in
one earlier plate. The label plane map may be measurable while the selected
reference plane as a function of the opposite pin is never constructed. -/
theorem earlier_plate_payment {H : Type*} [PseudoMetricSpace H] [MeasurableSpace H]
    [BorelSpace H] [SecondCountableTopology H]
    (μ : Measure X) (ν : Measure Y) [IsFiniteMeasure μ] [IsProbabilityMeasure ν]
    (D P : Set (Y × X)) (hD : MeasurableSet D) (hsub : D ⊆ P)
    (label : Y × X → H) (hl : Measurable label) (δ : ℝ)
    (band : Y → H → Set X) (M : ℝ≥0∞) (hMt : M ≠ ⊤)
    (hband : ∀ y H0, μ ((Prod.mk y ⁻¹' P) ∩ band y H0) ≤ M)
    (hcluster : ∀ y x x', (y,x) ∈ D → (y,x') ∈ D →
      dist (label (y,x)) (label (y,x')) ≤ δ → x' ∈ band y (label (y,x))) :
    (ν.prod μ) D ≤ M + ((ν.prod (μ.prod μ))
      {p : Y × (X × X) | δ < dist (label (p.1,p.2.1)) (label (p.1,p.2.2)) ∧
        (p.1,p.2.1) ∈ D ∧ (p.1,p.2.2) ∈ D}) ^ (1 / (2:ℝ)) := by
  let B : Set (Y × (X × X)) := {p | δ <
      dist (label (p.1,p.2.1)) (label (p.1,p.2.2))}
  have hm : Measurable (fun p : Y × (X × X) =>
      dist (label (p.1,p.2.1)) (label (p.1,p.2.2))) :=
    (hl.comp (measurable_fst.prodMk measurable_snd.fst)).dist
      (hl.comp (measurable_fst.prodMk measurable_snd.snd))
  have hB : MeasurableSet B := measurableSet_lt measurable_const hm
  have h := original_pair_payment μ ν D hD B hB M hMt (by
    intro y x hx
    apply (measure_mono (show ((Prod.mk y ⁻¹' D) \ Prod.mk x ⁻¹' (Prod.mk y ⁻¹' B)) ⊆
      ((Prod.mk y ⁻¹' P) ∩ band y (label (y,x))) from by
        intro x' hx'
        exact ⟨hsub hx'.1, hcluster y x x' hx hx'.1 (le_of_not_gt hx'.2)⟩)).trans
    exact hband y (label (y,x)))
  have he : B ∩ (fun p : Y × (X × X) => (p.1,p.2.1)) ⁻¹' D ∩
        (fun p : Y × (X × X) => (p.1,p.2.2)) ⁻¹' D =
      {p : Y × (X × X) | δ < dist (label (p.1,p.2.1)) (label (p.1,p.2.2)) ∧
        (p.1,p.2.1) ∈ D ∧ (p.1,p.2.2) ∈ D} := by
    ext p
    simp [B,and_assoc]
  rwa [he] at h

/-- If every fixed pair of first endpoints pays the same transverse
intersection bound, the ordered-pair gap integral pays it only once. -/
theorem transverse_mass_payment {H : Type*} [PseudoMetricSpace H] [MeasurableSpace H]
    [BorelSpace H] [SecondCountableTopology H]
    (μ : Measure X) (ν : Measure Y) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (D P : Set (Y × X)) (hD : MeasurableSet D) (hsub : D ⊆ P)
    (label : Y × X → H) (hl : Measurable label) (δ : ℝ)
    (band : Y → H → Set X) (M E : ℝ≥0∞) (hMt : M ≠ ⊤)
    (hband : ∀ y H0, μ ((Prod.mk y ⁻¹' P) ∩ band y H0) ≤ M)
    (hcluster : ∀ y x x', (y,x) ∈ D → (y,x') ∈ D →
      dist (label (y,x)) (label (y,x')) ≤ δ → x' ∈ band y (label (y,x)))
    (htransverse : ∀ x x', ν {y | δ < dist (label (y,x)) (label (y,x')) ∧
      (y,x) ∈ D ∧ (y,x') ∈ D} ≤ E) :
    (ν.prod μ) D ≤ M + E ^ (1 / (2:ℝ)) := by
  let C : Set (Y × (X × X)) :=
    {p | δ < dist (label (p.1,p.2.1)) (label (p.1,p.2.2)) ∧
      (p.1,p.2.1) ∈ D ∧ (p.1,p.2.2) ∈ D}
  have hm : Measurable (fun p : Y × (X × X) =>
    dist (label (p.1,p.2.1)) (label (p.1,p.2.2))) :=
    (hl.comp (measurable_fst.prodMk measurable_snd.fst)).dist
      (hl.comp (measurable_fst.prodMk measurable_snd.snd))
  have hC : MeasurableSet C := (measurableSet_lt measurable_const hm).inter
    (((measurable_fst.prodMk measurable_snd.fst) hD).inter
      ((measurable_fst.prodMk measurable_snd.snd) hD))
  have hE : (ν.prod (μ.prod μ)) C ≤ E := by
    rw [Measure.prod_apply_symm hC]
    calc
      _ ≤ ∫⁻ _ : X × X, E ∂(μ.prod μ) := lintegral_mono (fun p => htransverse p.1 p.2)
      _ = E := by simp
  apply (earlier_plate_payment μ ν D P hD hsub label hl δ band M hMt hband hcluster).trans
  exact add_le_add_left (ENNReal.rpow_le_rpow hE (by norm_num)) M

/-- Only the two selected finite plate certificate lists at the fixed
endpoints are charged. No global plane net enters the pair bound. -/
theorem certificate_pair_union {I J : Type*} (ν : Measure Y)
    (P : Finset I) (Q : Finset J) (A : Set Y)
    (C : I → J → Set Y) (B K L : ℝ≥0∞)
    (hP : (P.card : ℝ≥0∞) ≤ K) (hQ : (Q.card : ℝ≥0∞) ≤ L)
    (hsub : A ⊆ ⋃ i ∈ P, ⋃ j ∈ Q, C i j)
    (hC : ∀ i ∈ P, ∀ j ∈ Q, ν (C i j) ≤ B) :
    ν A ≤ K * L * B := by
  classical
  calc
    _ ≤ ν (⋃ i ∈ P, ⋃ j ∈ Q, C i j) := measure_mono hsub
    _ ≤ ∑ i ∈ P, ν (⋃ j ∈ Q, C i j) := measure_biUnion_finset_le _ _
    _ ≤ ∑ i ∈ P, ∑ j ∈ Q, B := Finset.sum_le_sum (fun i hi =>
      (measure_biUnion_finset_le _ _).trans (Finset.sum_le_sum (hC i hi)))
    _ = (P.card : ℝ≥0∞) * Q.card * B := by simp [nsmul_eq_mul,mul_assoc]
    _ ≤ K * L * B := mul_le_mul_right' (mul_le_mul' hP hQ) B

/-- The full averaging estimate from a fixed per-endpoint certificate
count and a uniform geometric pair intersection bound. The selected
certificate sets need not be measurable in the endpoints. -/
theorem certificate_pair_payment {I : Type*} {H : Type*}
    [PseudoMetricSpace H] [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]
    (μ : Measure X) (ν : Measure Y) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (D P : Set (Y × X)) (hD : MeasurableSet D) (hsub : D ⊆ P)
    (label : Y × X → H) (hl : Measurable label) (δ : ℝ)
    (band : Y → H → Set X) (M B K : ℝ≥0∞) (hMt : M ≠ ⊤)
    (hband : ∀ y H0, μ ((Prod.mk y ⁻¹' P) ∩ band y H0) ≤ M)
    (hcluster : ∀ y x x', (y,x) ∈ D → (y,x') ∈ D →
      dist (label (y,x)) (label (y,x')) ≤ δ → x' ∈ band y (label (y,x)))
    (cert : X → Finset I) (hcard : ∀ x, ((cert x).card : ℝ≥0∞) ≤ K)
    (C : X → X → I → I → Set Y)
    (hC : ∀ x x' i, i ∈ cert x → ∀ j, j ∈ cert x' → ν (C x x' i j) ≤ B)
    (hcover : ∀ x x', {y | δ < dist (label (y,x)) (label (y,x')) ∧
      (y,x) ∈ D ∧ (y,x') ∈ D} ⊆ ⋃ i ∈ cert x, ⋃ j ∈ cert x', C x x' i j) :
    (ν.prod μ) D ≤ M + (K * K * B) ^ (1 / (2:ℝ)) := by
  apply transverse_mass_payment μ ν D P hD hsub label hl δ band M (K*K*B) hMt hband hcluster
  intro x x'
  exact certificate_pair_union ν (cert x) (cert x') _ (C x x') B K K
    (hcard x) (hcard x') (hcover x x') (hC x x')

end PlatePairAverage
end Falconer
