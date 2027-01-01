import Falconer.RadialFamilyBootstrap
import Falconer.RadialActualOneScaleTwoSided
import Falconer.RadialPlateStartingCap

/-! Actual prepared class data for a decreasing sequence of finite
coarse relations yield the finite-resolution radial cap estimate on
each member. These are the relations needed by the analytic transfer,
not a replacement by the fixed limiting relation. -/
namespace Falconer
noncomputable section
open Set MeasureTheory
open scoped ENNReal

variable {X Y E F I J : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  [MeasurableSpace E] [PseudoMetricSpace E] [BorelSpace E] [SecondCountableTopology E]
  [MeasurableSpace F] [PseudoMetricSpace F] [BorelSpace F] [SecondCountableTopology F]

theorem radialActualOneScaleFamily_of_prepared
    (μ : Measure X) (ν : Measure Y) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (Γ : ℕ → Set (X × Y)) (π : X → Y → F) (π' : Y → X → E)
    (hπ : Measurable (fun p : X × Y => π p.1 p.2))
    (hπ' : Measurable (fun p : Y × X => π' p.1 p.2))
    (q ε c h : ℝ) (hc : 0 < c) (hh : 0 < h) (N₀ : ℕ) (L : ℝ≥0∞) (hL : L < ⊤)
    {I' J' : Type*}
    (hdata : ∀ N ≥ N₀, ∀ G ⊆ Γ N, MeasurableSet G →
      radialCapEstimate (radialOriginalPinTest μ ν π π') G q ε N →
      Nonempty (RadialActualOneScalePrepared μ ν G (fun p => π' p.1 p.2)
        ((2:ℝ)^N) q c h (radialDepthRadius N) L I J) ∧
      Nonempty (RadialActualOneScalePrepared ν μ (Prod.swap ⁻¹' G) (fun p => π p.1 p.2)
        ((2:ℝ)^N) q c h (radialDepthRadius N) L I' J')) :
    radialOneScaleFamilyGain (μ.prod ν) (radialOriginalPinTest μ ν π π') Γ q (2*c*h/5) ε := by
  let ρ := ENNReal.ofReal ((2:ℝ)^(-(c*h/40)))
  have hρ : ρ < 1 := by
    unfold ρ
    rw [← ENNReal.ofReal_one,ENNReal.ofReal_lt_ofReal_iff (by norm_num : (0:ℝ) < 1)]
    rw [← Real.rpow_zero (2:ℝ)]
    exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by nlinarith [mul_pos hc hh])
  have hfinite : (L+3)+(L+3) < ⊤ := ENNReal.add_lt_top.mpr
    ⟨ENNReal.add_lt_top.mpr ⟨hL,by norm_num⟩,ENNReal.add_lt_top.mpr ⟨hL,by norm_num⟩⟩
  refine ⟨(L+3)+(L+3),ρ,max 1 N₀,hfinite,hρ,?_⟩
  intro N hN G hG hGmeas hcap
  obtain ⟨⟨data⟩,⟨data'⟩⟩ := hdata N ((le_max_right _ _).trans hN) G hG hGmeas hcap
  have hR : 1 < (2:ℝ)^N := one_lt_pow₀ (by norm_num) (by omega : N ≠ 0)
  obtain ⟨H,hHmeas,hHsub,hloss,hcapH⟩ := data.oneSided μ ν G
    (fun p => π' p.1 p.2) hπ' ((2:ℝ)^N) q c h (radialDepthRadius N) hR hc.le L
  obtain ⟨K,hKmeas,hKsub,hloss',hcapK⟩ := data'.oneSided ν μ (Prod.swap ⁻¹' G)
    (fun p => π p.1 p.2) hπ ((2:ℝ)^N) q c h (radialDepthRadius N) hR hc.le L
  obtain ⟨D,hDm,hDloss,hDcap⟩ := radialActualOneScale_intersect μ ν G H K hGmeas
    hHmeas hKmeas hHsub hKsub π π' (radialDepthRadius N)
    _ _ _ hloss hloss' hcapH hcapK
  refine ⟨D,hDm,?_,?_⟩
  · apply hDloss.trans
    rw [show ((2:ℝ)^N)^(-c*h/40) = ((2:ℝ)^N)^(-(c*h/40)) by congr 1; ring,
      radialActualOneScale_rate]
    change (L+3)*ρ^N+(L+3)*ρ^N ≤ ((L+3)+(L+3))*ρ^N
    rw [← add_mul]
  · rw [← radialActualOneScale_radius]
    exact hDcap


theorem radialPreparedFamily_start
    (μ : Measure X) (ν : Measure Y) (π : X → Y → F) (π' : Y → X → E)
    (Γ : ℕ → Set (X × Y)) (hΓ : ∀ N, MeasurableSet (Γ N))
    {s C : ℝ}
    (hinit : ∀ N : ℕ, ∀ p r, radialDepthRadius N ≤ r → r ≤ 1 →
      radialOriginalPinTest μ ν π π' (Γ N) p r ≤ ENNReal.ofReal (C*r^s)) :
    radialAvailableFamily (μ.prod ν) (radialOriginalPinTest μ ν π π') Γ s := by
  intro e he
  obtain ⟨N₀,hN₀⟩ := exists_nat_gt (Real.log (max 1 C)/(e*Real.log 2))
  have hl : 0 < e*Real.log 2 := mul_pos he (Real.log_pos (by norm_num))
  refine ⟨0,0,N₀,by simp,by simp,?_⟩
  intro N hN
  refine ⟨Γ N,hΓ N,Subset.rfl,by simp,?_⟩
  intro pin r hr hr1
  have hrp := (radialDepthRadius_pos N).trans_le hr
  apply (hinit N pin r hr hr1).trans
  apply ENNReal.ofReal_le_ofReal
  apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hrp.le _)
  have hN' : (N₀:ℝ) ≤ N := by exact_mod_cast hN
  have hlog := (div_lt_iff₀ hl).mp (hN₀.trans_le hN')
  have hC : 0 < max (1:ℝ) C := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  calc
    C ≤ max 1 C := le_max_right _ _
    _ = Real.exp (Real.log (max 1 C)) := (Real.exp_log hC).symm
    _ ≤ Real.exp (Real.log 2*(e*N)) := Real.exp_le_exp.mpr (by nlinarith)
    _ = (2:ℝ)^(e*N) := (Real.rpow_def_of_pos (by norm_num) _).symm

/-- The finite output of the radial bootstrap in the exact form
needed by the oscillatory analytic stage: each N has a good subrelation
of the actual coarse relation at that N, with power-small original
product loss and the prescribed angular loss at every tested radius.
Each intermediate exponent's real prepared class data remain explicit. -/
theorem radialPreparedFamily_endpoint
    (μ : Measure X) (ν : Measure Y) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (Γ : ℕ → Set (X × Y)) (hΓ : ∀ N, MeasurableSet (Γ N)) (hΓanti : Antitone Γ)
    (π : X → Y → F) (π' : Y → X → E)
    (hπ : Measurable (fun p : X × Y => π p.1 p.2))
    (hπ' : Measurable (fun p : Y × X => π' p.1 p.2))
    {s₀ τ C : ℝ} (hs₀ : 0 ≤ s₀) (hsτ : s₀ ≤ τ)
    (hinit : ∀ N : ℕ, ∀ p r, radialDepthRadius N ≤ r → r ≤ 1 →
      radialOriginalPinTest μ ν π π' (Γ N) p r ≤ ENNReal.ofReal (C*r^s₀))
    {I' J' : Type*}
    (hdata : ∀ q, s₀ ≤ q → q < τ → ∃ c h ε : ℝ, 0 < c ∧ 0 < h ∧ 0 < ε ∧
      ∃ N₀ : ℕ, ∃ L : ℝ≥0∞, L < ⊤ ∧
        ∀ N ≥ N₀, ∀ G ⊆ Γ N, MeasurableSet G →
          radialCapEstimate (radialOriginalPinTest μ ν π π') G q ε N →
          Nonempty (RadialActualOneScalePrepared μ ν G (fun p => π' p.1 p.2)
            ((2:ℝ)^N) q c h (radialDepthRadius N) L I J) ∧
          Nonempty (RadialActualOneScalePrepared ν μ (Prod.swap ⁻¹' G) (fun p => π p.1 p.2)
            ((2:ℝ)^N) q c h (radialDepthRadius N) L I' J')) :
    radialAvailableFamily (μ.prod ν) (radialOriginalPinTest μ ν π π') Γ τ := by
  apply radialAvailableFamily_endpoint (μ.prod ν) (radialOriginalPinTest μ ν π π') Γ hΓanti
    (radialOriginalPinTest_relation_mono μ ν π π')
    (radialOriginalPinTest_mass_le_one μ ν π π')
    (radialOriginalPinTest_radius_mono μ ν π π') hs₀ hsτ
    (radialPreparedFamily_start μ ν π π' Γ hΓ hinit)
  intro q hq hqτ
  obtain ⟨c,h,ε,hc,hh,hε,N₀,L,hLf,hprep⟩ := hdata q hq hqτ
  exact ⟨2*c*h/5,by positivity,ε,hε,
    radialActualOneScaleFamily_of_prepared μ ν Γ π π' hπ hπ' q ε c h hc hh N₀ L hLf hprep⟩

end
end Falconer
