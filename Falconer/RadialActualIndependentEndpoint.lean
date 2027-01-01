import Falconer.RadialActualIndependentLoss

/-! Independent-loss radial preparation feeds the complete available
exponent closure, both on the finite antitone coarse family and on a
fixed common positive relation. The intermediate local score/linear
incidence data remain explicit. -/
namespace Falconer
noncomputable section
open Set MeasureTheory
open scoped ENNReal
variable {X Y E F I J : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  [MeasurableSpace E] [PseudoMetricSpace E] [BorelSpace E] [SecondCountableTopology E]
  [MeasurableSpace F] [PseudoMetricSpace F] [BorelSpace F] [SecondCountableTopology F]

theorem radialActualIndependentFamily_endpoint
    (μ : Measure X) (ν : Measure Y) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (Γ : ℕ → Set (X × Y)) (hΓ : ∀ N, MeasurableSet (Γ N)) (hΓanti : Antitone Γ)
    (π : X → Y → F) (π' : Y → X → E)
    (hπ : Measurable (fun p : X × Y => π p.1 p.2))
    (hπ' : Measurable (fun p : Y × X => π' p.1 p.2))
    {s₀ τ C : ℝ} (hs₀ : 0 ≤ s₀) (hsτ : s₀ ≤ τ)
    (hinit : ∀ N : ℕ, ∀ p r, radialDepthRadius N ≤ r → r ≤ 1 →
      radialOriginalPinTest μ ν π π' (Γ N) p r ≤ ENNReal.ofReal (C*r^s₀))
    {I' J' : Type*}
    (hdata : ∀ q, s₀ ≤ q → q < τ → ∃ c h ε β : ℝ, 0 < c ∧ 0 < h ∧ 0 < ε ∧ 0 < β ∧
      ∃ N₀ : ℕ, ∃ L : ℝ≥0∞, L < ⊤ ∧
        ∀ N ≥ N₀, ∀ G ⊆ Γ N, MeasurableSet G →
          radialCapEstimate (radialOriginalPinTest μ ν π π') G q ε N →
          Nonempty (RadialActualIndependentPrepared μ ν G (fun p => π' p.1 p.2)
            ((2:ℝ)^N) q c h (radialDepthRadius N) β L I J) ∧
          Nonempty (RadialActualIndependentPrepared ν μ (Prod.swap ⁻¹' G) (fun p => π p.1 p.2)
            ((2:ℝ)^N) q c h (radialDepthRadius N) β L I' J')) :
    radialAvailableFamily (μ.prod ν) (radialOriginalPinTest μ ν π π') Γ τ := by
  apply radialAvailableFamily_endpoint (μ.prod ν) (radialOriginalPinTest μ ν π π') Γ hΓanti
    (radialOriginalPinTest_relation_mono μ ν π π')
    (radialOriginalPinTest_mass_le_one μ ν π π')
    (radialOriginalPinTest_radius_mono μ ν π π') hs₀ hsτ
    (radialPreparedFamily_start μ ν π π' Γ hΓ hinit)
  intro q hq hqτ
  obtain ⟨c,h,ε,β,hc,hh,hε,hβ,N₀,L,hLf,hprep⟩ := hdata q hq hqτ
  exact ⟨2*c*h/5,by positivity,ε,hε,
    radialActualIndependentFamily_gain μ ν Γ π π' hπ hπ' q ε c h β hc hh hβ N₀ L hLf hprep⟩

theorem radialActualIndependentFixed_endpoint
    (μ : Measure X) (ν : Measure Y) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (Γ : Set (X × Y)) (hΓ : MeasurableSet Γ)
    (π : X → Y → F) (π' : Y → X → E)
    (hπ : Measurable (fun p : X × Y => π p.1 p.2))
    (hπ' : Measurable (fun p : Y × X => π' p.1 p.2))
    {s₀ τ C : ℝ} (hs₀ : 0 ≤ s₀) (hsτ : s₀ ≤ τ)
    (hinit : ∀ p r, 0 < r → r ≤ 1 →
      radialOriginalPinTest μ ν π π' Γ p r ≤ ENNReal.ofReal (C*r^s₀))
    {I' J' : Type*}
    (hdata : ∀ q, s₀ ≤ q → q < τ → ∃ c h ε β : ℝ, 0 < c ∧ 0 < h ∧ 0 < ε ∧ 0 < β ∧
      ∃ N₀ : ℕ, ∃ L : ℝ≥0∞, L < ⊤ ∧
        ∀ N ≥ N₀, ∀ G ⊆ Γ, MeasurableSet G →
          radialCapEstimate (radialOriginalPinTest μ ν π π') G q ε N →
          Nonempty (RadialActualIndependentPrepared μ ν G (fun p => π' p.1 p.2)
            ((2:ℝ)^N) q c h (radialDepthRadius N) β L I J) ∧
          Nonempty (RadialActualIndependentPrepared ν μ (Prod.swap ⁻¹' G) (fun p => π p.1 p.2)
            ((2:ℝ)^N) q c h (radialDepthRadius N) β L I' J')) :
    radialAvailable (μ.prod ν) (radialOriginalPinTest μ ν π π') Γ τ := by
  exact radialActualIndependentFamily_endpoint μ ν (fun _ => Γ) (fun _ => hΓ)
    (fun _ _ _ => Subset.rfl) π π' hπ hπ' hs₀ hsτ
    (fun N p r hr hr1 => hinit p r ((radialDepthRadius_pos N).trans_le hr) hr1) hdata

end
end Falconer
