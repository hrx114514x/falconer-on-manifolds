import Falconer.RadialActualOuterSlack

/-! Actual outer-contact estimate with the shared separated Log
geometry; choose constants and the starting scale uniformly first.
The inputs are the true retained reference profile, original reverse
angular cap law, and original relation support. -/
namespace Falconer
namespace FrostmanCube
noncomputable section
open Set Metric MeasureTheory
open scoped ENNReal
variable {d : ℕ} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]
  [SecondCountableTopology E]

theorem radialOuterChart_payment_eventual
    (C : FrostmanCube d) (coord : E ≃L[ℝ] (Fin d → ℝ))
    (μ : Measure (Fin d → ℝ)) (ν : Measure E)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (hroot : μ C.carrier = 1)
    (Log : E × E → E) (O : Set (E × E)) (P Z : Set E)
    (hC : ∀ x ∈ C.carrier, coord.symm x ∈ Z) (hPZ : P ×ˢ Z ⊆ O)
    (hsep : Disjoint P Z) (x₀ : E) {δ K L : ℝ} (hK : 0 < K) (hL : 0 < L)
    (hP : P ⊆ closedBall x₀ δ) (hZ : Z ⊆ closedBall x₀ δ)
    (hgeo : ∀ x ∈ closedBall x₀ δ, ∀ x' ∈ closedBall x₀ δ, ∀ y ∈ closedBall x₀ δ,
      x ≠ x' → y ≠ x → y ≠ x' → ∀ r ≥ 0,
      ‖radialLogDirection Log y x-radialLogDirection Log y x'‖ ≤ r →
        ‖radialLogDirection Log x x'-radialLogDirection Log x y‖ ≤ K*r/dist x x' ∨
        ‖radialLogDirection Log x x'-(-radialLogDirection Log x y)‖ ≤ K*r/dist x x')
    {θ lam err ε q : ℝ} (hθ : 0 < θ) (hlam : 0 < lam) (hlamθ : lam ≤ θ/400)
    (herr : err ≤ θ/32) (hε : 0 ≤ ε) (hεθ : ε ≤ θ/16) (hq : 0 ≤ q) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ (M : ℕ), 0 < M →
      (d:ℝ)*(1/(M:ℝ)+1/(N:ℝ)) ≤ lam →
      ∀ ref, ref ∈ C.radialRetainedLeaves μ (ENNReal.ofReal (((2:ℝ)^N)^(-lam))) N →
      ∀ i j : ℕ, i ≤ j → j ≤ N →
      ∀ parent : List (Fin d → Bool), parent.length = i →
      ∀ Γ : Set ((Fin d → ℝ) × E), MeasurableSet Γ → Γ ⊆ C.carrier ×ˢ P →
      Γ ⊆ Prod.fst ⁻¹' (C.radialFixedLabelDensityBad μ lam N M)ᶜ →
      let π := fun p : E × (Fin d → ℝ) => radialLogBoxBorel Log O P (p.1,coord.symm p.2)
      Measurable π →
      (∀ z v r, radialDepthRadius N ≤ r → r ≤ 1 →
        (ν.restrict (Prod.mk z ⁻¹' Γ))
          ((fun p => radialLogDirection Log (coord.symm z) p) ⁻¹' closedBall v r) ≤
          ENNReal.ofReal (((2:ℝ)^N)^ε*r^q)) →
      ∀ profile : ℝ, (profile ≤ err+lam ∨ profile ≤ q/N+2*lam) →
      (∀ k, i ≤ k → k ≤ j →
        let m : ℕ → ℝ := fun a => dyadicAncestryEnvelope N (d:ℝ)
          (fun b => ancestryLogMass ((2:ℝ)^N) (C.radialAncestorMass μ ref b)) ((a:ℝ)/N)
        m i-m k ≤ -q*((k:ℝ)/N-(i:ℝ)/N)+profile) →
      (μ.prod ν) (radialActualBadParent μ (C.radialFixedLabelClass μ lam N M ref)
        (C.descend parent).carrier Γ π (L/2^j)
        (ENNReal.ofReal (((2:ℝ)^N)^(-q*((j:ℝ)/N-(i:ℝ)/N)+θ)))) ≤
        ENNReal.ofReal (((2:ℝ)^N)^(-θ/2)) *
          (μ.restrict (C.radialFixedLabelClass μ lam N M ref)) (C.descend parent).carrier := by
  -- Fix the cap constant uniformly from the full original source box.
  obtain ⟨Ccap,hcapC,hbox⟩ := radialOuterChart_actual_twoCap C coord Log O P Z
    hC hPZ hsep x₀ hK hL hP hZ hgeo (C.carrier ×ˢ P) Subset.rfl
  obtain ⟨n,hn⟩ := radialActualOuterSlack_choose d hθ hlam hlamθ herr hε hεθ hq hcapC
  refine ⟨max n 1,?_⟩
  intro N hN M hM hgap ref href i j hij hjN parent hparent Γ hΓ hΓbox hΓgood
  dsimp only
  intro hπ hcap profile hprofile hslope
  obtain ⟨hconst,hdim,hfirst,hlast,hcount⟩ := hn N ((le_max_left n 1).trans hN)
  have hprofile' : profile+9*lam+θ/16 ≤ θ/8 := by
    rcases hprofile with h|h <;> linarith
  apply radialFixedLabelParent_outer_payment C μ ν hroot hlam N M
    (zero_lt_one.trans_le ((le_max_right n 1).trans hN)) hM hgap ref href
    i j hij hjN parent hparent Γ hΓ hΓgood _ hπ _ (L/2^j)
    q ε Ccap (θ/8) (θ/8) θ profile (θ/16) hq hε (by positivity) hcapC
    hconst hdim hprofile' hcount hslope hcap
  intro z hz k hk y hy hyQ
  have hzC : z ∈ C.carrier := C.descend_subset _ hz.1.2
  have hyC : y ∈ C.carrier := C.descend_subset _ hyQ
  obtain ⟨v,w,hh⟩ := hbox j k z hzC y hyC hy
  exact ⟨v,w,fun p hp => hh ⟨hΓbox hp.1,hp.2⟩⟩

end
end FrostmanCube
end Falconer
