import Falconer.RadialActualOuterDecay
import Falconer.RadialActualContactBounds

/-! Actual outer contact payment from the real original class's
conditional Frostman profile and the original reverse directional
cap law. The remaining local geometric premise is precisely the
two-cap containment on the physical annulus, not an outer score
or annular mass hypothesis. -/
namespace Falconer
namespace FrostmanCube
noncomputable section
open Set Metric MeasureTheory
open scoped ENNReal
variable {d : ℕ} {Y V : Type*} [MeasurableSpace Y]
  [PseudoMetricSpace V] [MeasurableSpace V] [BorelSpace V] [SecondCountableTopology V]

theorem radialFixedLabelParent_outer_payment
    (C : FrostmanCube d) (μ : Measure (Fin d → ℝ)) (ν : Measure Y)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (hroot : μ C.carrier = 1)
    {lam : ℝ} (hlam : 0 < lam) (N K : ℕ) (hN : 0 < N) (hK : 0 < K)
    (hgap : (d:ℝ)*(1/(K:ℝ)+1/(N:ℝ)) ≤ lam)
    (ref : List (Fin d → Bool))
    (href : ref ∈ C.radialRetainedLeaves μ (ENNReal.ofReal (((2:ℝ)^N)^(-lam))) N)
    (i j : ℕ) (hij : i ≤ j) (hjN : j ≤ N)
    (parent : List (Fin d → Bool)) (hparent : parent.length = i)
    (Γ : Set ((Fin d → ℝ) × Y)) (hΓ : MeasurableSet Γ)
    (hΓgood : Γ ⊆ Prod.fst ⁻¹' (C.radialFixedLabelDensityBad μ lam N K)ᶜ)
    (π : Y × (Fin d → ℝ) → V) (hπ : Measurable π)
    (rev : (Fin d → ℝ) → Y → V) (r : ℝ)
    (q ε Ccap e l θ profile errdim : ℝ)
    (hq : 0 ≤ q) (hε : 0 ≤ ε) (he : 0 ≤ e) (hcapC : 1 ≤ Ccap)
    (hconst : 2*Ccap^q ≤ ((2:ℝ)^N)^(e-ε))
    (hdim : (7^d:ℕ) ≤ ((2:ℝ)^N)^errdim)
    (hbudget : profile+9*lam+errdim ≤ l)
    (hcount : (N:ℝ)+1 ≤ ((2:ℝ)^N)^(θ/2-e-l))
    (hslope : ∀ k, i ≤ k → k ≤ j →
      let m : ℕ → ℝ := fun a => dyadicAncestryEnvelope N (d:ℝ)
        (fun b => ancestryLogMass ((2:ℝ)^N) (C.radialAncestorMass μ ref b)) ((a:ℝ)/N)
      m i-m k ≤ -q*((k:ℝ)/N-(i:ℝ)/N)+profile)
    (hcap : ∀ z v t, radialDepthRadius N ≤ t → t ≤ 1 →
      (ν.restrict (Prod.mk z ⁻¹' Γ)) ((rev z) ⁻¹' closedBall v t) ≤
        ENNReal.ofReal (((2:ℝ)^N)^ε*t^q))
    (hgeo : ∀ z ∈ (C.radialFixedLabelClass μ lam N K ref ∩ (C.descend parent).carrier) ∩
        (C.radialFixedLabelDensityBad μ lam N K)ᶜ,
      ∀ k ∈ Finset.Ico i j, ∀ y ∈ radialPhysicalAnnulus C.side z k,
        y ∈ (C.descend parent).carrier → ∃ v w : V,
        {p | (z,p) ∈ Γ} ∩ {p | dist (π (p,z)) (π (p,y)) ≤ r} ⊆
          (rev z) ⁻¹' (closedBall v (Ccap*(2:ℝ)^(-((j:ℝ)-(k:ℝ)))) ∪
            closedBall w (Ccap*(2:ℝ)^(-((j:ℝ)-(k:ℝ)))))) :
    (μ.prod ν) (radialActualBadParent μ (C.radialFixedLabelClass μ lam N K ref)
      (C.descend parent).carrier Γ π r
      (ENNReal.ofReal (((2:ℝ)^N)^(-q*((j:ℝ)/N-(i:ℝ)/N)+θ)))) ≤
      ENNReal.ofReal (((2:ℝ)^N)^(-θ/2))*
        (μ.restrict (C.radialFixedLabelClass μ lam N K ref)) (C.descend parent).carrier := by
  let A := C.radialFixedLabelClass μ lam N K ref
  let Q := (C.descend parent).carrier
  let W := (C.radialFixedLabelDensityBad μ lam N K)ᶜ
  let R := (2:ℝ)^N
  have hAm : MeasurableSet A := C.radialOriginalClass_measurable _ _ _ _ _ _
  have hWm : MeasurableSet W := by
    apply MeasurableSet.compl
    unfold radialFixedLabelDensityBad
    exact C.radialClassDensityBad_measurable _ _ _ (fun l => C.radialOriginalClass_measurable _ _ _ _ _ l) _ _
  apply radialActualParent_outer_dyadic μ ν A Q W hAm (C.descend parent).carrier_measurable hWm
    Γ hΓ hΓgood π hπ r C.side N i j hN hij hjN q e l θ he (by simp) hcount
  · intro z hz y hy
    change dist y z ≤ radialPhysicalRadius C.side i
    have hh := (C.descend parent).dist_le_side hy hz.1.2
    rwa [C.descend_side,hparent] at hh
  · intro z hz k hik hkj
    have hh := C.radialFixedLabelClass_ball_of_slope μ hroot hlam N K hN hK hgap ref href
      i k hik (hkj.trans hjN) parent hparent z hz.1.2 hz.1.1 hz.2 z
      (radialPhysicalRadius C.side k) le_rfl
      (-q*((k:ℝ)/N-(i:ℝ)/N)+profile) (hslope k hik hkj)
    apply hh.trans
    have hR0 : 0 < R := by positivity
    have hR1 : 1 ≤ R := one_le_pow₀ (by norm_num)
    calc
      _ ≤ ENNReal.ofReal (R^errdim)*
          ENNReal.ofReal (R^(-q*((k:ℝ)/N-(i:ℝ)/N)+profile+9*lam)) := by
        apply mul_le_mul_right'
        rw [← ENNReal.ofReal_natCast]
        exact ENNReal.ofReal_le_ofReal hdim
      _ = ENNReal.ofReal (R^(errdim+(-q*((k:ℝ)/N-(i:ℝ)/N)+profile+9*lam))) := by
        rw [← ENNReal.ofReal_mul (by positivity),← Real.rpow_add hR0]
      _ ≤ _ := ENNReal.ofReal_le_ofReal
        (Real.rpow_le_rpow_of_exponent_le hR1 (by linarith))
  · intro z hz k hk y hy
    have hmeas : MeasurableSet {p : Y | dist (π (p,z)) (π (p,y)) ≤ r} :=
      measurableSet_le ((hπ.comp (measurable_id.prodMk measurable_const)).dist
        (hπ.comp (measurable_id.prodMk measurable_const))) measurable_const
    by_cases hyQ : y ∈ Q
    · obtain ⟨v,w,hvw⟩ := hgeo z hz k hk y hy hyQ
      simpa only [hyQ,true_and] using radialOriginalReverse_twoCap_power ν (by simp) Γ rev z
        (measurable_prodMk_left hΓ) {p | dist (π (p,z)) (π (p,y)) ≤ r} v w N j k hN
          (Finset.mem_Ico.mp hk).2.le hjN hq hε hcapC hconst (hcap z) hvw hmeas
    · simp [hyQ]

end
end FrostmanCube
end Falconer
