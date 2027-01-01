import Falconer.RadialActualTreeDirections
import Falconer.RadialCoordinateEndpoint

/-! The globally measurable, pin-box extended directions are exactly
the original direction tests on retained separated pairs. -/
namespace Falconer
noncomputable section
open Set MeasureTheory
open scoped ENNReal
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]
  [SecondCountableTopology E]

theorem radialLogBoxBorel_pinTest_eq
    (μ ν : Measure E) (Log : E×E → E) (O O' Γ : Set (E×E))
    (P₁ P₂ : Set E)
    (hΓbox : Γ ⊆ P₁ ×ˢ P₂) (hΓ : Γ ⊆ O)
    (hΓ' : ∀ p ∈ Γ, (p.2,p.1) ∈ O')
    (p : (E×E) ⊕ (E×E)) (r : ℝ) :
    radialOriginalPinTest μ ν (fun x y => radialLogBoxBorel Log O P₁ (x,y))
      (fun x y => radialLogBoxBorel Log O' P₂ (x,y)) Γ p r =
        radialOriginalPinTest μ ν (radialLogDirection Log) (radialLogDirection Log) Γ p r := by
  cases p with
  | inl p =>
    obtain ⟨x,w⟩ := p
    change ν _ = ν _
    apply congrArg (fun A : Set E => ν A)
    ext y
    constructor <;> intro h
    · exact ⟨h.1,by simpa [radialLogBoxBorel_eq Log O P₁ x y (hΓbox h.1).1 (hΓ h.1)] using h.2⟩
    · exact ⟨h.1,by simpa [radialLogBoxBorel_eq Log O P₁ x y (hΓbox h.1).1 (hΓ h.1)] using h.2⟩
  | inr p =>
    obtain ⟨y,w⟩ := p
    change μ _ = μ _
    apply congrArg (fun A : Set E => μ A)
    ext x
    constructor <;> intro h
    · exact ⟨h.1,by simpa [radialLogBoxBorel_eq Log O' P₂ y x (hΓbox h.1).2 (hΓ' _ h.1)] using h.2⟩
    · exact ⟨h.1,by simpa [radialLogBoxBorel_eq Log O' P₂ y x (hΓbox h.1).2 (hΓ' _ h.1)] using h.2⟩

theorem radialLogBoxBorel_capEstimate_eq
    (μ ν : Measure E) (Log : E×E → E) (O O' Γ G : Set (E×E))
    (P₁ P₂ : Set E)
    (hΓbox : Γ ⊆ P₁ ×ˢ P₂) (hΓ : Γ ⊆ O)
    (hΓ' : ∀ p ∈ Γ, (p.2,p.1) ∈ O') (hG : G ⊆ Γ)
    (q ε : ℝ) (N : ℕ) :
    radialCapEstimate (radialOriginalPinTest μ ν
      (fun x y => radialLogBoxBorel Log O P₁ (x,y)) (fun x y => radialLogBoxBorel Log O' P₂ (x,y))) G q ε N ↔
    radialCapEstimate (radialOriginalPinTest μ ν (radialLogDirection Log) (radialLogDirection Log)) G q ε N := by
  unfold radialCapEstimate
  simp_rw [radialLogBoxBorel_pinTest_eq μ ν Log O O' G P₁ P₂
    (hG.trans hΓbox) (hG.trans hΓ) (fun p hp => hΓ' p (hG hp))]

end
end Falconer
