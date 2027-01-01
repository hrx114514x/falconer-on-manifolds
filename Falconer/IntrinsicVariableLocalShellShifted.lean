import Falconer.IntrinsicTinyVariableLocalShellShifted
import Falconer.ActualCompactSmallBorelPartition
import Falconer.ActualNormalizedCapTransfer
import Falconer.ActualSequencePreparedMaskShellFiniteGlue
import Falconer.ActualVariableDeficitRestriction
import Falconer.SmoothPatchTransverseOriginalAC
open Set MeasureTheory Metric Filter
open scoped ENNReal
namespace Falconer
noncomputable section
def IntrinsicVariableLocalShellShifted {E:Type*} [MetricSpace E] [Zero E] [MeasurableSpace E]
    (D:E×E→ℝ) (w:E→E→E) (r s S σ rectBudget:ℝ) (nθ:ℕ) : Prop :=
  ∀ (μ ν:Measure E) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (A B:Set E),
    IsCompact A → IsCompact B → Disjoint A B →
    A⊆ball (0:E) r → B⊆ball (0:E) r →
    ContinuousOn D (A×ˢB) → (∀ p∈A×ˢB,0<D p) →
    μ Aᶜ=0 → ν Bᶜ=0 → FrostmanBound μ s → FrostmanBound ν s →
    ∀ (I:Type) (idx:ℕ→Finset I) (X Y:ℕ→I→Set E),
      (∀ N,(idx N).card≤((2:ℝ)^N)^rectBudget) →
      (∀ N i,i∈idx N→MeasurableSet (X N i) ∧ MeasurableSet (Y N i)) →
      (∀ N i,i∈idx N→∀ j,j∈idx N→i≠j→Disjoint (X N i×ˢY N i) (X N j×ˢY N j)) →
      let ΓN := fun N=>⋃ i∈idx N,X N i×ˢY N i
      (∀ N,ΓN N⊆A×ˢB) →
      ∀ G:ℕ→Set (E×E),
        (∀ N,MeasurableSet (G N) ∧ G N⊆ΓN N ∧
          radialCapEstimate (radialOriginalPinTest μ ν w (fun y x=>w x y)) (G N) S σ N) →
        (∃ K e:ℝ,0≤K ∧ 0<e ∧ ∀ N,
          (μ.prod ν) (ΓN N\G N)≤ENNReal.ofReal (K*((2:ℝ)^N)^(-e))) →
        ActualVariablePreparedMaskShell (μ.prod ν) (shiftedPhysicalDistance D) nθ ΓN G

set_option maxHeartbeats 7000000 in
theorem intrinsic_variableLocalShellShifted_of_tiny {E:Type} [MetricSpace E] [Zero E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    (D:E×E→ℝ) (hD:Measurable D) (w:E→E→E) (r s S σ σ' rectBudget:ℝ) (nθ:ℕ)
    (hgap:σ<σ') (hTiny:IntrinsicTinyVariableLocalShellShifted D w r s S σ' rectBudget nθ) :
    IntrinsicVariableLocalShellShifted D w r s S σ rectBudget nθ := by
  classical
  intro μ ν iμ iν A B hA hB hdis hAr hBr hDc hDp hμ hν hFμ hFν L idx X Y hCard hRect hRectDis ΓN hΓN G hG hRate
  let m := μ.prod ν
  let f := fun p:E×E=>ENNReal.ofReal ((shiftedPhysicalDistance D p)^(-(nθ:ℝ)/2))
  have hΓNm : ∀ N,MeasurableSet (ΓN N) := fun N=>
    (idx N).measurableSet_biUnion (fun i hi=>(hRect N i hi).1.prod (hRect N i hi).2)
  have hAB : (A×ˢB).Nonempty := by
    have hAne : A.Nonempty := by
      by_contra hn
      have he : A=∅ := Set.not_nonempty_iff_eq_empty.mp hn
      simp [he,measure_univ] at hμ
    have hBne : B.Nonempty := by
      by_contra hn
      have he : B=∅ := Set.not_nonempty_iff_eq_empty.mp hn
      simp [he,measure_univ] at hν
    exact hAne.prod hBne
  have hDsc : ContinuousOn (shiftedPhysicalDistance D) (A×ˢB) := continuousOn_const.mul hDc
  obtain ⟨p,hp,hmin⟩ := (hA.prod hB).exists_isMinOn hAB hDsc
  obtain ⟨q,hq,hmax⟩ := (hA.prod hB).exists_isMaxOn hAB hDsc
  let a := shiftedPhysicalDistance D p
  let b := shiftedPhysicalDistance D q
  have ha : 0<a := mul_pos (by positivity) (hDp p hp)
  have hab : a≤b := hmin hq
  have hfin : ∀ N,IsFiniteMeasure ((m.restrict (ΓN N)).withDensity f) := by
    intro N
    let f' := fun p:E×E=>ENNReal.ofReal (clippedPhysicalDistanceWeight nθ a b (shiftedPhysicalDistance D p))
    have hW := clippedPhysicalDistanceWeight_properties nθ ha hab
    letI : IsFiniteMeasure ((m.restrict (ΓN N)).withDensity f') := charged_bounded_density_finite _ _ _
      ENNReal.ofReal_lt_top (fun p=>ENNReal.ofReal_le_ofReal ((hW.2.2.1 _).2))
    have he : (m.restrict (ΓN N)).withDensity f=(m.restrict (ΓN N)).withDensity f' := by
      apply withDensity_congr_ae
      filter_upwards [ae_restrict_mem (hΓNm N)] with z hz
      exact congrArg ENNReal.ofReal ((hW.2.2.2 _ ⟨hmin (hΓN N hz),hmax (hΓN N hz)⟩).symm)
    rw [he]
    infer_instance
  obtain ⟨K,e,hK,he,hTail⟩ := hRate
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
  apply actual_variablePreparedMaskShell_finite_partition m (shiftedPhysicalDistance D)
    (shiftedPhysicalDistance_measurable hD) nθ ΓN G hΓNm I F hFmeas hFdis
    (fun N=>by rw [hFu]; exact hΓN N) hfin
  intro ij hij
  obtain ⟨hi,hj⟩ := Finset.mem_product.mp hij
  obtain ⟨hCi,hPi,hCiPi,hPiA,hPix,hxPi⟩ := hCP ij.1 (Finset.mem_range.mp hi)
  obtain ⟨hEj,hZj,hEjZj,hZjB,hZjy,hyZj⟩ := hEZ ij.2 (Finset.mem_range.mp hj)
  let μ' := (μ (C ij.1))⁻¹•μ.restrict (C ij.1)
  let ν' := (ν (E' ij.2))⁻¹•ν.restrict (E' ij.2)
  let coeff := μ (C ij.1)*ν (E' ij.2)
  have hfct : m.restrict (F ij)=coeff•μ'.prod ν' := by
    dsimp [m, F, coeff, μ',ν']
    rw [charged_product_class_factorization,ENNReal.ofReal_toReal (measure_ne_top _ _),Measure.prod_prod]
    rfl
  by_cases hc : coeff=0
  · rw [hfct,hc,zero_smul]
    have H := actual_sequencePreparedMaskShell_zero (shiftedPhysicalDistance D) G
    change ActualSequencePreparedMaskShell (fun N=>(((0:Measure (E×E)).restrict (ΓN N)).withDensity f)) (shiftedPhysicalDistance D) G
    simpa using H
  have hctop : coeff≠⊤ := (ENNReal.mul_lt_top (measure_lt_top _ _) (measure_lt_top _ _)).ne
  have hinvtop : coeff⁻¹≠⊤ := ENNReal.inv_ne_top.mpr hc
  have hμpos : 0<μ (C ij.1) := (ENNReal.mul_pos_iff.mp (pos_iff_ne_zero.mpr hc)).1
  have hνpos : 0<ν (E' ij.2) := (ENNReal.mul_pos_iff.mp (pos_iff_ne_zero.mpr hc)).2
  obtain ⟨hμ'p,hμ'C,hμ'F⟩ := smoothPatch_normalized_restrict_frostman μ _ hCi hμpos hFμ
  obtain ⟨hν'p,hν'E,hν'F⟩ := smoothPatch_normalized_restrict_frostman ν _ hEj hνpos hFν
  letI : IsProbabilityMeasure μ' := hμ'p
  letI : IsProbabilityMeasure ν' := hν'p
  have hμ'P : μ' (P ij.1)ᶜ=0 := measure_mono_null (compl_subset_compl.mpr hCiPi) hμ'C
  have hν'Z : ν' (Z ij.2)ᶜ=0 := measure_mono_null (compl_subset_compl.mpr hEjZj) hν'E
  let Γi := fun N=>ΓN N∩F ij
  let Xi := fun N l=>X N l∩C ij.1
  let Yi := fun N l=>Y N l∩E' ij.2
  have hRect' := fun N=>actual_rectangles_restrict_product (idx N) (X N) (Y N) (C ij.1) (E' ij.2)
    (fun i hi=>(hRect N i hi).1) (fun i hi=>(hRect N i hi).2) hCi hEj (hRectDis N)
  have hΓi : (fun N=>⋃ l∈idx N,Xi N l×ˢYi N l)=Γi := by
    funext N
    exact (hRect' N).1.symm
  obtain ⟨N₀,hN₀⟩ := actual_normalized_original_pin_cap_eventual μ ν _ _ hμpos hνpos w G hgap
    (fun N=>(hG N).2.2)
  let Gi := fun N=>if N₀≤N then G N∩F ij else ∅
  have hGi (N:ℕ) : MeasurableSet (Gi N) ∧ Gi N⊆Γi N ∧
      radialCapEstimate (radialOriginalPinTest μ' ν' w (fun y x=>w x y)) (Gi N) S σ' N := by
    by_cases hn:N₀≤N
    · rw [show Gi N=G N∩F ij from if_pos hn]
      exact ⟨(hG N).1.inter (hFmeas _ hij),inter_subset_inter_left _ (hG N).2.1,hN₀ N hn⟩
    · rw [show Gi N=∅ from if_neg hn]
      refine ⟨MeasurableSet.empty,empty_subset _,?_⟩
      intro p t ht ht1
      cases p with
      | inl q => rcases q with ⟨u,v⟩; simp [radialOriginalPinTest]
      | inr q => rcases q with ⟨u,v⟩; simp [radialOriginalPinTest]
  obtain ⟨K',hK',hRate'⟩ := actual_normalized_variable_deficit_restrict μ ν _ _ hCi hEj hμpos hνpos ΓN G
    hΓNm (fun N=>(hG N).1) K e hK hTail
  obtain ⟨K'',hK'',hRate''⟩ := actual_variable_deficit_initial_empty (μ'.prod ν') Γi (fun N=>G N∩F ij)
    N₀ K' e hK' he (fun N _=>hRate' N)
  have hloc := hTiny μ' ν' _ _ (x ij.1) (y ij.2) ρ hρ hxPi hyZj hPix hZjy
    (show 16*ρ≤dist (x ij.1) (y ij.2) from (show 16*ρ≤sep by dsimp [ρ]; linarith).trans (hsepAB _ (hPiA hxPi) _ (hZjB hyZj)))
    hPi hZj (hdis.mono hPiA hZjB) (hPiA.trans hAr) (hZjB.trans hBr)
    (hDc.mono (Set.prod_mono hPiA hZjB)) (fun p hp=>hDp p ⟨hPiA hp.1,hZjB hp.2⟩) hμ'P hν'Z hμ'F hν'F
    L idx Xi Yi hCard (fun N=>(hRect' N).2.1) (fun N=>(hRect' N).2.2)
  have hΓi' (N:ℕ) : (⋃ l∈idx N,Xi N l×ˢYi N l)=Γi N := congrFun hΓi N
  have Hloc := hloc
    (fun N=>by
      change (⋃ l∈idx N,Xi N l×ˢYi N l)⊆_
      rw [hΓi']
      exact inter_subset_right.trans (Set.prod_mono hCiPi hEjZj))
    Gi (fun N=>by
      change MeasurableSet (Gi N) ∧ Gi N⊆(⋃ l∈idx N,Xi N l×ˢYi N l) ∧ _
      rw [hΓi']
      exact hGi N)
    ⟨K'',e,hK'',he,fun N=>by
      change (μ'.prod ν') ((⋃ l∈idx N,Xi N l×ˢYi N l)\Gi N)≤_
      rw [hΓi']
      exact hRate'' N⟩
  rw [hΓi] at Hloc
  let M := fun N=>((μ'.prod ν').restrict (Γi N)).withDensity f
  have hM : ∀ N,((m.restrict (F ij)).restrict (ΓN N)).withDensity f=coeff•M N := by
    intro N
    have hh : μ'.prod ν'=coeff⁻¹•m.restrict (F ij) := actual_normalized_product_restrict_eq μ ν _ _ hμpos hνpos
    dsimp [M]
    rw [hh,Measure.restrict_smul,withDensity_smul_measure,smul_smul,ENNReal.mul_inv_cancel hc hctop,one_smul]
    rw [Measure.restrict_restrict ((hΓNm N).inter (hFmeas _ hij)),Measure.restrict_restrict (hΓNm N)]
    congr 2
    change ΓN N∩F ij=(ΓN N∩F ij)∩F ij
    simp [inter_assoc]
  letI : ∀ N,IsFiniteMeasure (M N) := by
    intro N
    have hh : M N=coeff⁻¹•((m.restrict (F ij)).restrict (ΓN N)).withDensity f := by
      rw [hM N,smul_smul,ENNReal.inv_mul_cancel hc hctop,one_smul]
    rw [hh,Measure.restrict_restrict (hΓNm N),inter_comm,←Measure.restrict_restrict (hFmeas _ hij),
      ←restrict_withDensity (hFmeas _ hij)]
    letI : IsFiniteMeasure ((m.restrict (ΓN N)).withDensity f) := hfin N
    exact ⟨by rw [Measure.smul_apply,smul_eq_mul]; exact ENNReal.mul_lt_top (lt_top_iff_ne_top.mpr hinvtop) (measure_lt_top _ _)⟩
  have Hseq : ActualSequencePreparedMaskShell M (shiftedPhysicalDistance D) Gi := Hloc
  have Hscale := actual_sequencePreparedMaskShell_smul M (shiftedPhysicalDistance D) Gi coeff hctop Hseq
  have HG := actual_sequencePreparedMaskShell_mono _ _ Gi G (fun N=>by
    by_cases hN:N₀≤N
    · simpa [Gi,hN] using (inter_subset_left : G N∩F ij⊆G N)
    · simp [Gi,hN]) Hscale
  change ActualSequencePreparedMaskShell (fun N=>((m.restrict (F ij)).restrict (ΓN N)).withDensity f) (shiftedPhysicalDistance D) G
  convert HG using 1
  funext N
  exact hM N
end
end Falconer
