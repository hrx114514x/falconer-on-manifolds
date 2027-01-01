import Falconer.RadialPreparedFamily
import Falconer.RadialActualTreeDirections

/-! Preliminary regularization loss is charged at its own positive
exponent. It is generally chosen much smaller than the middle-contact
gain, and must NOT be forced to decay at the local score's exponent.
The minimum decay governs deletions; the cap gain stays unchanged. -/
namespace Falconer
noncomputable section
open Set MeasureTheory
open scoped ENNReal
variable {X Y E F I J : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  [MeasurableSpace E] [PseudoMetricSpace E] [BorelSpace E] [SecondCountableTopology E]
  [MeasurableSpace F] [PseudoMetricSpace F] [BorelSpace F] [SecondCountableTopology F]

structure RadialActualIndependentPrepared
    (μ : Measure X) (ν : Measure Y) (Γ : Set (X × Y)) (π : Y × X → E)
    (R q c h δ β : ℝ) (L : ℝ≥0∞) (I J : Type*) where
  G : Set (X × Y)
  Gmeas : MeasurableSet G
  Gsub : G ⊆ Γ
  Gcost : (μ.prod ν) (Γ \ G) ≤ L * ENNReal.ofReal (R^(-β))
  data : RadialActualOneScaleData μ ν G π R q c h δ I J

theorem RadialActualIndependentPrepared.oneSided
    (μ : Measure X) (ν : Measure Y) [IsProbabilityMeasure μ] [SFinite ν]
    (Γ : Set (X × Y)) (π : Y × X → E) (hπ : Measurable π)
    (R q c h δ β : ℝ) (hR : 1 < R) (hc : 0 ≤ c)
    (L : ℝ≥0∞) (prep : RadialActualIndependentPrepared μ ν Γ π R q c h δ β L I J) :
    ∃ G : Set (X × Y), MeasurableSet G ∧ G ⊆ Γ ∧
      (μ.prod ν) (Γ \ G) ≤ (L+3) * ENNReal.ofReal (R^(-(min β (c*h/40)))) ∧
      ∀ p v, μ {z | (z,p) ∈ G ∧ dist (π (p,z)) v ≤ δ} ≤
        ENNReal.ofReal (R^(-(q+2*c*h/5))) := by
  obtain ⟨H,hHm,hHs,hHl,hHcap⟩ := prep.data.oneSided μ ν prep.G prep.Gmeas π hπ R q c h δ hR hc
  refine ⟨H,hHm,hHs.trans prep.Gsub,?_,hHcap⟩
  have hsub : Γ \ H ⊆ (Γ \ prep.G) ∪ (prep.G \ H) := by
    intro x hx
    by_cases hg : x ∈ prep.G
    · exact Or.inr ⟨hg,hx.2⟩
    · exact Or.inl ⟨hx.1,hg⟩
  calc
    _ ≤ (μ.prod ν) (Γ \ prep.G) + (μ.prod ν) (prep.G \ H) :=
      (measure_mono hsub).trans (measure_union_le _ _)
    _ ≤ L * ENNReal.ofReal (R^(-β)) + 3*ENNReal.ofReal (R^(-c*h/40)) :=
      add_le_add prep.Gcost hHl
    _ ≤ L*ENNReal.ofReal (R^(-(min β (c*h/40))))+
        3*ENNReal.ofReal (R^(-(min β (c*h/40)))) := by
      apply add_le_add <;> apply mul_le_mul_left' <;> apply ENNReal.ofReal_le_ofReal <;>
        apply Real.rpow_le_rpow_of_exponent_le hR.le
      · exact neg_le_neg (min_le_left _ _)
      · have := min_le_right β (c*h/40)
        linarith
    _ = _ := by rw [add_mul]

/-- Two actual directions, with separate preliminary loss exponent β
and contact gain exponent 2ch/5. The proof works for the finite coarse
family needed at each N, not merely a fixed limiting relation. -/
theorem radialActualIndependentFamily_gain
    (μ : Measure X) (ν : Measure Y) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (Γ : ℕ → Set (X × Y)) (π : X → Y → F) (π' : Y → X → E)
    (hπ : Measurable (fun p : X × Y => π p.1 p.2))
    (hπ' : Measurable (fun p : Y × X => π' p.1 p.2))
    (q ε c h β : ℝ) (hc : 0 < c) (hh : 0 < h) (hβ : 0 < β)
    (N₀ : ℕ) (L : ℝ≥0∞) (hL : L < ⊤) {I' J' : Type*}
    (hdata : ∀ N ≥ N₀, ∀ G ⊆ Γ N, MeasurableSet G →
      radialCapEstimate (radialOriginalPinTest μ ν π π') G q ε N →
      Nonempty (RadialActualIndependentPrepared μ ν G (fun p => π' p.1 p.2)
        ((2:ℝ)^N) q c h (radialDepthRadius N) β L I J) ∧
      Nonempty (RadialActualIndependentPrepared ν μ (Prod.swap ⁻¹' G) (fun p => π p.1 p.2)
        ((2:ℝ)^N) q c h (radialDepthRadius N) β L I' J')) :
    radialOneScaleFamilyGain (μ.prod ν) (radialOriginalPinTest μ ν π π') Γ q (2*c*h/5) ε := by
  let b := min β (c*h/40)
  let ρ := ENNReal.ofReal ((2:ℝ)^(-b))
  have hb : 0 < b := lt_min hβ (by positivity)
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
  obtain ⟨H,hHmeas,hHsub,hloss,hcapH⟩ := data.oneSided μ ν G
    (fun p => π' p.1 p.2) hπ' ((2:ℝ)^N) q c h (radialDepthRadius N) β hR hc.le L
  obtain ⟨K,hKmeas,hKsub,hloss',hcapK⟩ := data'.oneSided ν μ (Prod.swap ⁻¹' G)
    (fun p => π p.1 p.2) hπ ((2:ℝ)^N) q c h (radialDepthRadius N) β hR hc.le L
  obtain ⟨D,hDm,hDloss,hDcap⟩ := radialActualOneScale_intersect μ ν G H K hGmeas
    hHmeas hKmeas hHsub hKsub π π' (radialDepthRadius N)
    _ _ _ hloss hloss' hcapH hcapK
  refine ⟨D,hDm,?_,?_⟩
  · apply hDloss.trans
    change (L+3)*ENNReal.ofReal (((2:ℝ)^N)^(-b))+
      (L+3)*ENNReal.ofReal (((2:ℝ)^N)^(-b)) ≤ ((L+3)+(L+3))*ρ^N
    rw [radialActualOneScale_rate]
    change (L+3)*ρ^N+(L+3)*ρ^N ≤ ((L+3)+(L+3))*ρ^N
    rw [← add_mul]
  · rw [← radialActualOneScale_radius]
    exact hDcap

end
end Falconer
