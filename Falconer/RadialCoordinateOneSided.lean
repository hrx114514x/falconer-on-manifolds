import Falconer.RadialActualIndependentLoss

/-! Transport the actual coordinate-source one-sided prepared result
back to the original measure, rather than treating the chart law as
a new independent endpoint law. Both orientations can use their own
source coordinate equivalences. -/
namespace Falconer
noncomputable section
open Set MeasureTheory Metric
open scoped ENNReal
variable {X X' Y Y' E F I J I' J' : Type*} [MeasurableSpace X] [MeasurableSpace X']
  [MeasurableSpace Y] [MeasurableSpace Y']
  [PseudoMetricSpace E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
  [PseudoMetricSpace F] [MeasurableSpace F] [BorelSpace F] [SecondCountableTopology F]

theorem radialOneSided_coordinate_transport
    (μ : Measure X) (ν : Measure Y) [SFinite μ] [SFinite ν]
    (f : X ≃ᵐ X') (Γ : Set (X×Y))
    (π : Y×X → E) (hπ : Measurable π)
    (δ : ℝ) (a e : ℝ≥0∞)
    (H : Set (X'×Y)) (hHm : MeasurableSet H)
    (hHs : H ⊆ (Prod.map f.symm id) ⁻¹' Γ)
    (hGm : MeasurableSet Γ)
    (hloss : ((μ.map f).prod ν) (((Prod.map f.symm id) ⁻¹' Γ)\H) ≤ e)
    (hcap : ∀ p v, (μ.map f) {z | (z,p) ∈ H ∧ dist (π (p,f.symm z)) v ≤ δ} ≤ a) :
    ∃ G : Set (X×Y), MeasurableSet G ∧ G ⊆ Γ ∧ (μ.prod ν) (Γ\G) ≤ e ∧
      ∀ p v, μ {z | (z,p) ∈ G ∧ dist (π (p,z)) v ≤ δ} ≤ a := by
  let ψ : X×Y → X'×Y := Prod.map f id
  let χ : X'×Y → X×Y := Prod.map f.symm id
  have hψ : Measurable ψ := f.measurable.prodMap measurable_id
  have hχ : Measurable χ := f.symm.measurable.prodMap measurable_id
  let G := ψ ⁻¹' H
  have he : ∀ p, χ (ψ p)=p := by intro p; simp [χ,ψ,Prod.map]
  refine ⟨G,hψ hHm,?_,?_,?_⟩
  · intro p hp
    have hp' : χ (ψ p)∈Γ := hHs hp
    rwa [he p] at hp'
  · have hmap := Measure.map_prod_map μ ν f.measurable (measurable_id : Measurable (id : Y→Y))
    rw [Measure.map_id] at hmap
    have hset : ψ ⁻¹' ((χ ⁻¹' Γ)\H) = Γ\G := by
      ext p
      change (χ (ψ p) ∈ Γ ∧ ψ p ∉ H) ↔ _
      rw [he p]
      rfl
    have hm : MeasurableSet ((χ ⁻¹' Γ)\H) := (hχ hGm).diff hHm
    rw [← hset,← Measure.map_apply hψ hm,← hmap]
    exact hloss
  · intro p v
    have hm : MeasurableSet {z : X' | (z,p) ∈ H ∧ dist (π (p,f.symm z)) v ≤ δ} :=
      (hHm.preimage measurable_prodMk_right).inter
        (measurableSet_le (((hπ.comp (measurable_prodMk_left.comp f.symm.measurable)).dist measurable_const)) measurable_const)
    have heq : f ⁻¹' {z : X' | (z,p) ∈ H ∧ dist (π (p,f.symm z)) v ≤ δ} =
        {z : X | (z,p) ∈ G ∧ dist (π (p,z)) v ≤ δ} := by
      ext z
      simp [G,ψ,Prod.map]
    rw [← heq,← Measure.map_apply f.measurable hm]
    exact hcap p v

theorem radialCoordinateIndependentPrepared_oneSided
    (μ : Measure X) (ν : Measure Y) [IsProbabilityMeasure μ] [SFinite ν]
    (f : X ≃ᵐ X') (Γ : Set (X×Y)) (hΓ : MeasurableSet Γ)
    (π : Y×X → E) (hπ : Measurable π)
    (R q c h δ β : ℝ) (hR : 1<R) (hc : 0≤c)
    (L : ℝ≥0∞)
    (prep : RadialActualIndependentPrepared (μ.map f) ν ((Prod.map f.symm id) ⁻¹' Γ)
      (fun p => π (p.1,f.symm p.2)) R q c h δ β L I J) :
    ∃ G : Set (X×Y), MeasurableSet G ∧ G ⊆ Γ ∧
      (μ.prod ν) (Γ\G) ≤ (L+3)*ENNReal.ofReal (R^(-(min β (c*h/40)))) ∧
      ∀ p v, μ {z | (z,p) ∈ G ∧ dist (π (p,z)) v ≤ δ} ≤
        ENNReal.ofReal (R^(-(q+2*c*h/5))) := by
  haveI : IsProbabilityMeasure (μ.map f) := isProbabilityMeasure_map f.measurable.aemeasurable
  have hπ' : Measurable (fun p : Y×X' => π (p.1,f.symm p.2)) :=
    hπ.comp (measurable_id.prodMap f.symm.measurable)
  obtain ⟨H,hHm,hHs,hloss,hcap⟩ := prep.oneSided (μ.map f) ν _ _ hπ' R q c h δ β hR hc L
  exact radialOneSided_coordinate_transport μ ν f Γ π hπ δ _ _ H hHm hHs hΓ hloss hcap

theorem radialCoordinateIndependentFamily_gain
    (μ : Measure X) (ν : Measure Y) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (f : X ≃ᵐ X') (g : Y ≃ᵐ Y')
    (Γ : ℕ → Set (X×Y)) (π : X → Y → F) (π' : Y → X → E)
    (hπ : Measurable (fun p : X×Y => π p.1 p.2))
    (hπ' : Measurable (fun p : Y×X => π' p.1 p.2))
    (q ε c h β : ℝ) (hc : 0<c) (hh : 0<h) (hβ : 0<β)
    (N₀ : ℕ) (L : ℝ≥0∞) (hL : L<⊤)
    (hdata : ∀ N ≥ N₀, ∀ G ⊆ Γ N, MeasurableSet G →
      radialCapEstimate (radialOriginalPinTest μ ν π π') G q ε N →
      Nonempty (RadialActualIndependentPrepared (μ.map f) ν ((Prod.map f.symm id) ⁻¹' G)
        (fun p => π' p.1 (f.symm p.2)) ((2:ℝ)^N) q c h (radialDepthRadius N) β L I J) ∧
      Nonempty (RadialActualIndependentPrepared (ν.map g) μ
        ((Prod.map g.symm id) ⁻¹' (Prod.swap ⁻¹' G))
        (fun p => π p.1 (g.symm p.2)) ((2:ℝ)^N) q c h (radialDepthRadius N) β L I' J')) :
    radialOneScaleFamilyGain (μ.prod ν) (radialOriginalPinTest μ ν π π') Γ q (2*c*h/5) ε := by
  let b := min β (c*h/40)
  let ρ := ENNReal.ofReal ((2:ℝ)^(-b))
  have hb : 0<b := lt_min hβ (by positivity)
  have hρ : ρ < 1 := by
    unfold ρ
    rw [← ENNReal.ofReal_one,ENNReal.ofReal_lt_ofReal_iff (by norm_num : (0:ℝ) < 1)]
    rw [← Real.rpow_zero (2:ℝ)]
    exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (neg_neg_of_pos hb)
  have hfinite : (L+3)+(L+3) < ⊤ := ENNReal.add_lt_top.mpr
    ⟨ENNReal.add_lt_top.mpr ⟨hL,by norm_num⟩,ENNReal.add_lt_top.mpr ⟨hL,by norm_num⟩⟩
  refine ⟨(L+3)+(L+3),ρ,max 1 N₀,hfinite,hρ,?_⟩
  intro N hN G hG hGmeas hcap
  obtain ⟨⟨data⟩,⟨data'⟩⟩ := hdata N ((le_max_right _ _).trans hN) G hG hGmeas hcap
  have hR : 1 < (2:ℝ)^N := one_lt_pow₀ (by norm_num) (by omega : N ≠ 0)
  obtain ⟨H,hHmeas,hHsub,hloss,hcapH⟩ := radialCoordinateIndependentPrepared_oneSided
    μ ν f G hGmeas (fun p => π' p.1 p.2) hπ' ((2:ℝ)^N) q c h (radialDepthRadius N) β hR hc.le L data
  obtain ⟨K,hKmeas,hKsub,hloss',hcapK⟩ := radialCoordinateIndependentPrepared_oneSided
    ν μ g (Prod.swap ⁻¹' G) (hGmeas.preimage measurable_swap)
    (fun p => π p.1 p.2) hπ ((2:ℝ)^N) q c h (radialDepthRadius N) β hR hc.le L data'
  obtain ⟨D,hDm,hDloss,hDcap⟩ := radialActualOneScale_intersect μ ν G H K hGmeas
    hHmeas hKmeas hHsub hKsub π π' (radialDepthRadius N)
    _ _ _ hloss hloss' hcapH hcapK
  refine ⟨D,hDm,?_,?_⟩
  · apply hDloss.trans
    change (L+3)*ENNReal.ofReal (((2:ℝ)^N)^(-b))+(L+3)*ENNReal.ofReal (((2:ℝ)^N)^(-b)) ≤
      ((L+3)+(L+3))*ρ^N
    rw [radialActualOneScale_rate]
    change (L+3)*ρ^N+(L+3)*ρ^N ≤ ((L+3)+(L+3))*ρ^N
    rw [← add_mul]
  · rw [← radialActualOneScale_radius]
    exact hDcap

end
end Falconer
