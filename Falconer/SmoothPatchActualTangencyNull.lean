import Falconer.SmoothPatchMeasurableTangent

namespace Falconer
open Set Metric MeasureTheory Filter
open scoped Topology ContDiff NNReal ENNReal

theorem smoothPatch_measurable_extend_continuousOn
    {X Y : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] [TopologicalSpace Y] [MeasurableSpace Y]
    [BorelSpace Y] [Nonempty Y]
    (A : Set X) (hA : MeasurableSet A) (f : X → Y) (hf : ContinuousOn f A) :
    ∃ g : X → Y, Measurable g ∧ ∀ x ∈ A, g x = f x := by
  obtain ⟨g,hg,he⟩ := (MeasurableEmbedding.subtype_coe hA).exists_measurable_extend
    hf.restrict.measurable (fun _ => inferInstance)
  exact ⟨g,hg,fun x hx => congrFun he (⟨x,hx⟩ : A)⟩

set_option maxHeartbeats 3000000 in
/-- For two compact smooth original patches, actual smooth chart and
Log fields supply all measurable extensions needed to remove the
nonincluded tangential relation. The anchor-order is (pin,input). -/
theorem FrostmanBound.null_actual_smooth_log_noninclusion
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {m : ℕ} {μ ν : Measure E} {s : ℝ≥0}
    (h : FrostmanBound μ s) (hm : (m : ℝ≥0) < s)
    (Log : E × E → E) (T : Set (E × E)) (hT : IsOpen T)
    (hLog : ContDiffOn ℝ 2 Log T)
    (ψ φ : EuclideanSpace ℝ (Fin (m+1)) → E)
    (P Q : Set (EuclideanSpace ℝ (Fin (m+1))))
    (hP : IsOpen P) (hQ : IsOpen Q)
    (hψ : ContDiffOn ℝ 2 ψ P) (hφ : ContDiffOn ℝ 2 φ Q)
    (K L : Set (EuclideanSpace ℝ (Fin (m+1))))
    (hK : IsCompact K) (hL : IsCompact L)
    (hKP : K ⊆ P) (hLQ : L ⊆ Q)
    (hiψ : InjOn ψ K) (hiφ : InjOn φ L) :
    (ν.prod μ) ((fun p : EuclideanSpace ℝ (Fin (m+1)) × EuclideanSpace ℝ (Fin (m+1)) =>
      (φ p.1,ψ p.2)) '' {p ∈ L ×ˢ K | (φ p.1,ψ p.2) ∈ T ∧
        Log (φ p.1,ψ p.2) ∈ LinearMap.range (fderiv ℝ φ p.1).toLinearMap ∧
        ¬ LinearMap.range ((fderiv ℝ (fun z => Log (φ p.1,z)) (ψ p.2)).comp
          (fderiv ℝ ψ p.2)).toLinearMap ≤ LinearMap.range (fderiv ℝ φ p.1).toLinearMap}) = 0 := by
  obtain ⟨χ,hχ,hχK,hχInv⟩ := smoothPatch_compact_chart_measurable_inverse ψ K hK
    (hψ.continuousOn.mono hKP) hiψ
  obtain ⟨ζ,hζ,hζL,hζInv⟩ := smoothPatch_compact_chart_measurable_inverse φ L hL
    (hφ.continuousOn.mono hLQ) hiφ
  obtain ⟨C,hC,hCeq⟩ := smoothPatch_measurable_extend_continuousOn P hP.measurableSet
    (fderiv ℝ ψ) (hψ.continuousOn_fderiv_of_isOpen hP (by norm_num))
  obtain ⟨D,hD,hDeq⟩ := smoothPatch_measurable_extend_continuousOn Q hQ.measurableSet
    (fderiv ℝ φ) (hφ.continuousOn_fderiv_of_isOpen hQ (by norm_num))
  obtain ⟨L₀,hL₀,hL₀eq⟩ := smoothPatch_measurable_extend_continuousOn T hT.measurableSet Log hLog.continuousOn
  have hB : ContinuousOn (fun p : E × E => fderiv ℝ (fun z => Log (p.1,z)) p.2) T := by
    apply ((hLog.continuousOn_fderiv_of_isOpen hT (by norm_num)).clm_comp
      (continuous_const.continuousOn (f := fun _ : E × E => ContinuousLinearMap.inr ℝ E E))).congr
    intro p hp
    exact (((hLog.contDiffAt (hT.mem_nhds hp)).differentiableAt (by norm_num)).hasFDerivAt.comp p.2
      (hasFDerivAt_prodMk_right (𝕜 := ℝ) p.1 p.2)).fderiv
  obtain ⟨B,hBmeas,hBeq⟩ := smoothPatch_measurable_extend_continuousOn T hT.measurableSet _ hB
  let J := T ∩ ((Prod.fst ⁻¹' (φ '' L)) ∩ (Prod.snd ⁻¹' (ψ '' K)))
  have hJ : MeasurableSet J := hT.measurableSet.inter
    ((measurable_fst (hL.image_of_continuousOn (hφ.continuousOn.mono hLQ)).measurableSet).inter
      (measurable_snd (hK.image_of_continuousOn (hψ.continuousOn.mono hKP)).measurableSet))
  let H := fun y => D (ζ y)
  let B₀ := fun p : E × E => (B p).comp (C (χ p.2))
  have hHmeas : Measurable (fun p : E × E => H p.1) := hD.comp (hζ.comp measurable_fst)
  have hB₀meas : Measurable B₀ := by
    unfold B₀
    change Measurable ((fun p : (E →L[ℝ] E) × (EuclideanSpace ℝ (Fin (m+1)) →L[ℝ] E) => p.1.comp p.2) ∘ (fun p : E × E => (B p,C (χ p.2))))
    apply (show Continuous (fun p : (E →L[ℝ] E) × (EuclideanSpace ℝ (Fin (m+1)) →L[ℝ] E) =>
      p.1.comp p.2) from continuous_fst.clm_comp continuous_snd).measurable.comp
    exact hBmeas.prodMk (hC.comp (hχ.comp measurable_snd))
  have hn := h.null_joint_actual_log_noninclusion_measurable_extension (ν := ν)
    hm (fun y x => Log (y,x)) H ψ χ J hJ
    (fun p hp' => ⟨hχInv _ hp'.2.2,
      ((hψ.contDiffAt (hP.mem_nhds (hKP (hχK hp'.2.2)))).of_le (by norm_num)),
      ((hLog.contDiffAt (hT.mem_nhds hp'.1)).comp p.2
        ((contDiff_const.prodMk contDiff_id).contDiffAt)).of_le (by norm_num)⟩)
    (fun v => ((ContinuousLinearMap.apply ℝ E v).continuous.measurable.comp hHmeas))
    L₀ B₀ hL₀ (fun w => (ContinuousLinearMap.apply ℝ E w).continuous.measurable.comp hB₀meas)
    (fun p hp' => hL₀eq p hp'.1)
    (fun p hp' => by
      dsimp [B₀]
      rw [hBeq p hp'.1,hCeq _ (hKP (hχK hp'.2.2))])
  apply le_antisymm _ (zero_le _)
  refine (measure_mono (show _ ⊆ _ from ?_)).trans_eq hn
  rintro _ ⟨p,⟨hpKL,hpt,hz,hne⟩,rfl⟩
  have hx : ψ p.2 ∈ ψ '' K := ⟨p.2,hpKL.2,rfl⟩
  have hy : φ p.1 ∈ φ '' L := ⟨p.1,hpKL.1,rfl⟩
  have hχp : χ (ψ p.2) = p.2 := hiψ (hχK hx) hpKL.2 (hχInv _ hx)
  have hζp : ζ (φ p.1) = p.1 := hiφ (hζL hy) hpKL.1 (hζInv _ hy)
  refine ⟨⟨hpt,hy,hx⟩,?_,?_⟩
  · change Log (φ p.1,ψ p.2) ∈ LinearMap.range (H (φ p.1)).toLinearMap
    simp only [H,hζp,hDeq _ (hLQ hpKL.1)]
    exact hz
  · change ¬ LinearMap.range ((fderiv ℝ (fun z => Log (φ p.1,z)) (ψ p.2)).comp
      (fderiv ℝ ψ (χ (ψ p.2)))).toLinearMap ≤ LinearMap.range (H (φ p.1)).toLinearMap
    simp only [H,hζp,hχp,hDeq _ (hLQ hpKL.1)]
    exact hne

end Falconer
