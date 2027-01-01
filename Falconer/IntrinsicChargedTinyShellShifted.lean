import Falconer.ActualPreparedMaskShellFiniteGlue
import Falconer.ActualCompactSmallBorelPartition
import Falconer.ActualNormalizedCapTransfer
import Falconer.ActualWeightedClassFactor
import Falconer.ActualShiftedWeightMeasureScale
import Falconer.SmoothPatchTransverseOriginalAC
open Set MeasureTheory Metric Filter
open scoped ENNReal NNReal
namespace Falconer
noncomputable section
/-- This local contract is only for genuinely tiny separated compact
endpoint supports, with the same actual weighted full-product relation.
The 16-fold margin leaves room for terminal grid cells. -/
def IntrinsicChargedTinyLocalShellShifted {E:Type*} [MetricSpace E] [Zero E] [MeasurableSpace E]
    (D:E×E→ℝ) (w:E→E→E) (r s S σ nθ:ℝ) : Prop :=
  ∀ (μ ν:Measure E) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (A B:Set E) (x y:E) (R:ℝ),0<R → x∈A → y∈B →
    A⊆closedBall x R → B⊆closedBall y R → 16*R≤dist x y →
    IsCompact A → IsCompact B → Disjoint A B →
    A⊆ball (0:E) r → B⊆ball (0:E) r →
    ContinuousOn D (A×ˢB) → (∀ p∈A×ˢB,0<D p) →
    μ Aᶜ=0 → ν Bᶜ=0 → FrostmanBound μ s → FrostmanBound ν s →
    ∀ G:ℕ→Set (E×E),
      (∀ N,MeasurableSet (G N) ∧ G N⊆A×ˢB ∧
        radialCapEstimate (radialOriginalPinTest μ ν w (fun y x=>w x y)) (G N) S σ N) →
      (∃ C e:ℝ,0≤C ∧ 0<e ∧ ∀ N,
        (((μ.prod ν).restrict (A×ˢB)).withDensity
          (fun p=>ENNReal.ofReal ((D p)^(-nθ/2)))) (G N)ᶜ≤ENNReal.ofReal (C*((2:ℝ)^N)^(-e))) →
      SmoothPatchPreparedMaskShell
        (((μ.prod ν).restrict (A×ˢB)).withDensity
          (fun p=>ENNReal.ofReal ((shiftedPhysicalDistance D p)^(-nθ/2)))) (shiftedPhysicalDistance D) G

set_option maxHeartbeats 6000000 in
/-- The tiny separated support shell is sufficient for every original
compact separated rectangle. The partition is fixed before the depth
and the normalized original cap constants are paid by the strict gap
in the exponent, never by replacing the original cap set. -/
theorem intrinsic_chargedLocalShellShifted_of_tiny {E:Type} [MetricSpace E] [Zero E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    (D:E×E→ℝ) (hD:Measurable D) (w:E→E→E) (r s S σ σ' nθ:ℝ)
    (hgap:σ<σ') (hTiny:IntrinsicChargedTinyLocalShellShifted D w r s S σ' nθ) :
    IntrinsicChargedLocalShellShifted D w r s S σ nθ := by
  classical
  intro μ ν iμ iν A B hA hB hdis hAr hBr hDc hDp hμ hν hFμ hFν G hG α iα β iβ hα hβ hTV
  let f := fun p:E×E=>ENNReal.ofReal ((D p)^(-nθ/2))
  let fs := fun p:E×E=>ENNReal.ofReal ((shiftedPhysicalDistance D p)^(-nθ/2))
  let m := ((μ.prod ν).restrict (A×ˢB)).withDensity f
  let ms := ((μ.prod ν).restrict (A×ˢB)).withDensity fs
  letI : IsFiniteMeasure m := ⟨by
    have hh := measure_lt_top α univ
    rw [hα,Measure.map_apply hD MeasurableSet.univ,preimage_univ] at hh
    exact hh⟩
  have hAB : MeasurableSet (A×ˢB) := hA.measurableSet.prod hB.measurableSet
  have hDae : ∀ᵐ p ∂(μ.prod ν).restrict (A×ˢB),0≤D p := by
    filter_upwards [ae_restrict_mem hAB] with p hp using (hDp p hp).le
  have hms : ms=ENNReal.ofReal ((2*Real.pi)⁻¹^(-nθ/2)) • m :=
    actual_shifted_weight_measure_scale _ D hD hDae nθ
  letI : IsFiniteMeasure ms := by
    rw [hms]
    exact ⟨by rw [Measure.smul_apply,smul_eq_mul]; exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)⟩
  obtain ⟨C₀,e,hC₀,he,hRate⟩ := hTV
  have hTail : ∀ N,m (G N)ᶜ≤ENNReal.ofReal (C₀*((2:ℝ)^N)^(-e)) := by
    intro N
    rw [←actual_restrict_map_tv_eq m D hD _ (hG N).1]
    have hb : (m.restrict (G N)).map D=β N := by
      rw [hβ N]
      unfold m
      rw [restrict_withDensity (hG N).1,Measure.restrict_restrict (hG N).1,
        inter_eq_left.mpr (hG N).2.1]
    have hbs : ((m.restrict (G N)).map D).toSignedMeasure=(β N).toSignedMeasure := by
      ext V hV
      rw [Measure.toSignedMeasure_apply_measurable hV,Measure.toSignedMeasure_apply_measurable hV,hb]
    have has : (m.map D).toSignedMeasure=α.toSignedMeasure := by
      ext V hV
      rw [Measure.toSignedMeasure_apply_measurable hV,Measure.toSignedMeasure_apply_measurable hV]
      congr 1
      exact hα.symm
    rw [hbs,has]
    exact hRate N
  obtain ⟨sep,hsep,hsepAB⟩ := actual_compact_disjoint_uniform_separation A B hA hB hdis
  let ρ := sep/32
  have hρ : 0<ρ := by positivity
  obtain ⟨n,C,P,x,hCP,hCdis,hCu⟩ := actual_compact_small_borel_partition A hA hρ
  obtain ⟨mLen,E',Z,y,hEZ,hEdis,hEu⟩ := actual_compact_small_borel_partition B hB hρ
  let I := (Finset.range n).product (Finset.range mLen)
  let F := fun ij:ℕ×ℕ=>C ij.1×ˢE' ij.2
  have hFmeas : ∀ ij∈I,MeasurableSet (F ij) := by
    intro ij hij
    obtain ⟨hi,hj⟩ := Finset.mem_product.mp hij
    exact (hCP _ (Finset.mem_range.mp hi)).1.prod (hEZ _ (Finset.mem_range.mp hj)).1
  have hFdis := charged_product_class_disjoint (Finset.range n) (Finset.range mLen) C E'
    (fun i hi j hj=>hCdis i (Finset.mem_range.mp hi) j (Finset.mem_range.mp hj))
    (fun i hi j hj=>hEdis i (Finset.mem_range.mp hi) j (Finset.mem_range.mp hj))
  have hFu : (⋃ ij∈I,F ij)=A×ˢB := by
    ext p
    constructor
    · intro hp
      obtain ⟨ij,hij,hpij⟩ := mem_iUnion₂.mp hp
      obtain ⟨hi,hj⟩ := Finset.mem_product.mp hij
      exact ⟨by rw [←hCu]; exact mem_iUnion₂.mpr ⟨ij.1,hi,hpij.1⟩,
        by rw [←hEu]; exact mem_iUnion₂.mpr ⟨ij.2,hj,hpij.2⟩⟩
    · intro hp
      rw [←hCu,←hEu] at hp
      obtain ⟨i,hi,hci⟩ := mem_iUnion₂.mp hp.1
      obtain ⟨j,hj,hej⟩ := mem_iUnion₂.mp hp.2
      exact mem_iUnion₂.mpr ⟨(i,j),Finset.mem_product.mpr ⟨hi,hj⟩,⟨hci,hej⟩⟩
  have hEach : ∀ ij∈I,SmoothPatchPreparedMaskShell (ms.restrict (F ij)) (shiftedPhysicalDistance D) G := by
    intro ij hij
    obtain ⟨hi,hj⟩ := Finset.mem_product.mp hij
    obtain ⟨hCi,hPi,hCiPi,hPiA,hPix,hxPi⟩ := hCP ij.1 (Finset.mem_range.mp hi)
    obtain ⟨hEj,hZj,hEjZj,hZjB,hZjy,hyZj⟩ := hEZ ij.2 (Finset.mem_range.mp hj)
    let μ' := (μ (C ij.1))⁻¹•μ.restrict (C ij.1)
    let ν' := (ν (E' ij.2))⁻¹•ν.restrict (E' ij.2)
    let coeff := μ (C ij.1)*ν (E' ij.2)
    let m' := ((μ'.prod ν').restrict (P ij.1×ˢZ ij.2)).withDensity f
    let ms' := ((μ'.prod ν').restrict (P ij.1×ˢZ ij.2)).withDensity fs
    have hfct : m.restrict (F ij)=coeff•m' :=
      actual_weighted_class_factor μ ν _ _ _ _ hCi hEj hPi.measurableSet hZj.measurableSet hCiPi hEjZj A B
        (hCiPi.trans hPiA) (hEjZj.trans hZjB) f
    have hsfct : ms.restrict (F ij)=coeff•ms' :=
      actual_weighted_class_factor μ ν _ _ _ _ hCi hEj hPi.measurableSet hZj.measurableSet hCiPi hEjZj A B
        (hCiPi.trans hPiA) (hEjZj.trans hZjB) fs
    by_cases hcoeff : coeff=0
    · rw [hsfct,hcoeff,zero_smul]
      exact smoothPatch_preparedMaskShell_zero _ _
    have hcoefftop : coeff≠⊤ := (ENNReal.mul_lt_top (measure_lt_top _ _) (measure_lt_top _ _)).ne
    have hinvtop : coeff⁻¹≠⊤ := ENNReal.inv_ne_top.mpr hcoeff
    have hμpos : 0<μ (C ij.1) := (ENNReal.mul_pos_iff.mp (pos_iff_ne_zero.mpr hcoeff)).1
    have hνpos : 0<ν (E' ij.2) := (ENNReal.mul_pos_iff.mp (pos_iff_ne_zero.mpr hcoeff)).2
    obtain ⟨hμ'p,hμ'C,hμ'F⟩ := smoothPatch_normalized_restrict_frostman μ _ hCi hμpos hFμ
    obtain ⟨hν'p,hν'E,hν'F⟩ := smoothPatch_normalized_restrict_frostman ν _ hEj hνpos hFν
    letI : IsProbabilityMeasure μ' := hμ'p
    letI : IsProbabilityMeasure ν' := hν'p
    have hμ'P : μ' (P ij.1)ᶜ=0 := measure_mono_null (compl_subset_compl.mpr hCiPi) hμ'C
    have hν'Z : ν' (Z ij.2)ᶜ=0 := measure_mono_null (compl_subset_compl.mpr hEjZj) hν'E
    have hm' : m'=coeff⁻¹•m.restrict (F ij) := by rw [hfct,smul_smul,ENNReal.inv_mul_cancel hcoeff hcoefftop,one_smul]
    have hms' : ms'=coeff⁻¹•ms.restrict (F ij) := by rw [hsfct,smul_smul,ENNReal.inv_mul_cancel hcoeff hcoefftop,one_smul]
    letI : IsFiniteMeasure m' := by
      rw [hm']; exact ⟨by rw [Measure.smul_apply,smul_eq_mul]; exact ENNReal.mul_lt_top (lt_top_iff_ne_top.mpr hinvtop) (measure_lt_top _ _)⟩
    letI : IsFiniteMeasure ms' := by
      rw [hms']; exact ⟨by rw [Measure.smul_apply,smul_eq_mul]; exact ENNReal.mul_lt_top (lt_top_iff_ne_top.mpr hinvtop) (measure_lt_top _ _)⟩
    obtain ⟨N₀,hN₀⟩ := actual_normalized_original_pin_cap_eventual μ ν _ _ hμpos hνpos w G hgap
      (fun N=>(hG N).2.2)
    let G' := fun N=>if N₀≤N then G N∩F ij else ∅
    have hG' (N:ℕ) : MeasurableSet (G' N) ∧ G' N⊆P ij.1×ˢZ ij.2 ∧
        radialCapEstimate (radialOriginalPinTest μ' ν' w (fun y x=>w x y)) (G' N) S σ' N := by
      by_cases hn:N₀≤N
      · rw [show G' N=G N∩F ij from if_pos hn]
        exact ⟨(hG N).1.inter (hCi.prod hEj),inter_subset_right.trans (Set.prod_mono hCiPi hEjZj),hN₀ N hn⟩
      · rw [show G' N=∅ from if_neg hn]
        refine ⟨MeasurableSet.empty,empty_subset _,?_⟩
        intro p t ht ht1
        cases p with
        | inl q => rcases q with ⟨u,v⟩; simp [radialOriginalPinTest]
        | inr q => rcases q with ⟨u,v⟩; simp [radialOriginalPinTest]
    have ht' : ∀ N≥N₀,m' (G N∩F ij)ᶜ≤ENNReal.ofReal (coeff⁻¹.toReal*C₀*((2:ℝ)^N)^(-e)) := by
      intro N hN
      rw [hm',Measure.smul_apply,smul_eq_mul,Measure.restrict_apply ((hG N).1.inter (hFmeas _ hij)).compl]
      have hs : (G N∩F ij)ᶜ∩F ij⊆(G N)ᶜ := by
        rintro p ⟨hp,hc⟩ hpg
        exact hp ⟨hpg,hc⟩
      refine (mul_le_mul_left' ((measure_mono hs).trans (hTail N)) _).trans_eq ?_
      rw [←ENNReal.ofReal_toReal hinvtop,←ENNReal.ofReal_mul ENNReal.toReal_nonneg,mul_assoc,
        ENNReal.toReal_ofReal ENNReal.toReal_nonneg]
    obtain ⟨C',hC',hTail'⟩ := actual_shell_tail_initial_empty m' (fun N=>G N∩F ij) N₀
      (coeff⁻¹.toReal*C₀) e (by positivity) he ht'
    have hloc : SmoothPatchPreparedMaskShell ms' (shiftedPhysicalDistance D) G' :=
      hTiny μ' ν' _ _ (x ij.1) (y ij.2) ρ hρ hxPi hyZj hPix hZjy
        (show 16*ρ≤dist (x ij.1) (y ij.2) from (show 16*ρ≤sep by dsimp [ρ]; linarith).trans (hsepAB _ (hPiA hxPi) _ (hZjB hyZj)))
        hPi hZj (hdis.mono hPiA hZjB) (hPiA.trans hAr) (hZjB.trans hBr)
        (hDc.mono (Set.prod_mono hPiA hZjB)) (fun p hp=>hDp p ⟨hPiA hp.1,hZjB hp.2⟩) hμ'P hν'Z hμ'F hν'F G' hG'
        ⟨C',e,hC',he,hTail'⟩
    have hlocG : SmoothPatchPreparedMaskShell ms' (shiftedPhysicalDistance D) G :=
      smoothPatch_preparedMaskShell_mono _ _ G' G (fun N=>by
        by_cases hN:N₀≤N
        · simpa [G',hN] using (inter_subset_left : G N∩F ij⊆G N)
        · simp [G',hN]) hloc
    rw [hsfct]
    exact smoothPatch_preparedMaskShell_smul _ _ G coeff hcoefftop hlocG
  have H := smoothPatch_preparedMaskShell_finset_restrict ms (shiftedPhysicalDistance D)
    (shiftedPhysicalDistance_measurable hD) G I F hFmeas hFdis hEach
  rw [hFu] at H
  have hmsR : ms.restrict (A×ˢB)=ms := by
    unfold ms
    rw [restrict_withDensity hAB,Measure.restrict_restrict hAB,inter_self]
  rwa [hmsR] at H
end
end Falconer
