import Falconer.ActualLiteralOuterLiftTransport
import Falconer.ActualNamedShellCoordinate
open Set MeasureTheory Metric
open scoped ENNReal ContDiff
namespace Falconer
noncomputable section
variable {E V H : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] [SecondCountableTopology V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
  [MeasurableSpace H] [BorelSpace H] {d N : ℕ}
/-- The genuine two-family outer A word symbols under actual affine
coordinates have exactly the original mixed child H, with the
separate class model masses and the unchanged actual phases. -/
theorem actualLiteralOuter_normalizedH_eq
    (ctx₁ ctx₂ : ActualLiteralNamedContext E d N) (c i : ℕ)
    (hq₁:0<ctx₁.q) (hq₂:0<ctx₂.q) (hc:c≤N) (hc4:4*c≤N)
    (F G : E≃ᵐ E) (X Y:Set E)
    (hM₁:0<ctx₁.mass c) (hM₂:0<ctx₂.mass c) (hΦ₁:Measurable ctx₁.phase) (hΦ₂:Measurable ctx₂.phase)
    (η : E→ℝ) (hη:ContDiff ℝ ∞ η) (hηc:HasCompactSupport η)
    (L : (ℝ×V)≃L[ℝ] E) (e:E) (T:V→ₗᵢ[ℝ] E)
    (hsupp:tsupport η⊆{q | 0<(L.symm q).1})
    (word₁ word₂ : List (Fin (Module.finrank ℝ V))) (W amp₁ amp₂ : ℝ)
    (m₁ m₂ : E→ℂ) (hm₁:Measurable m₁) (hm₂:Measurable m₂)
    (ex ey : E→H) (hex:Measurable ex) (hey:Measurable ey) (ξ₁ ξ₂:H)
    (hamp₁:0<amp₁) (hamp₂:0<amp₂) :
    let u₁ := actualLiteralOuterLiftEndpoint ctx₁ F η L e T word₁ W amp₁ m₁ ex ξ₁
    let u₂ := actualLiteralOuterLiftEndpoint ctx₂ G η L e T word₂ W amp₂ m₂ ey ξ₂
    let b₁ := fun z=>amp₁⁻¹ • shellGraphCarrier ex ξ₁
      (shellActualSphereLift η L e T word₁
        (fun z => m₁ (F z.1)*(actualOuterPhysicalEndpointMask N ctx₁.basis ctx₁.origin ctx₁.cube ctx₁.profile
          ctx₁.q c i ctx₁.tests ctx₁.pole (F z.1,z.2):ℂ)) W) z
    let b₂ := fun z=>amp₂⁻¹ • shellGraphCarrier ey ξ₂
      (shellActualSphereLift η L e T word₂
        (fun z => m₂ (G z.1)*(actualOuterPhysicalEndpointMask N ctx₂.basis ctx₂.origin ctx₂.cube ctx₂.profile
          ctx₂.q c i ctx₂.tests ctx₂.pole (G z.1,z.2):ℂ)) W) z
    shellNamedH (ctx₁.measure.map F.symm) (ctx₂.measure.map G.symm) (F.symm '' X) (G.symm '' Y)
      (ctx₁.mass c) (ctx₂.mass c) (fun z=>ctx₁.phase (z.1,F z.2)) (fun z=>ctx₂.phase (z.1,G z.2))
      b₁ b₂ d ((2:ℝ)^c) ((2:ℝ)^N) =
    shellNamedH ctx₁.measure ctx₂.measure X Y (ctx₁.mass c) (ctx₂.mass c) ctx₁.phase ctx₂.phase
      (actualLiteralOuterLiftSymbol ctx₁ c i u₁) (actualLiteralOuterLiftSymbol ctx₂ c i u₂) d ((2:ℝ)^c) ((2:ℝ)^N) := by
  dsimp only
  rw [←actualLiteralOuterLiftEndpoint_symbol_eq ctx₁ c i F η L e T word₁ W amp₁ m₁ ex ξ₁,
      ←actualLiteralOuterLiftEndpoint_symbol_eq ctx₂ c i G η L e T word₂ W amp₂ m₂ ey ξ₂]
  let u₁ := actualLiteralOuterLiftEndpoint ctx₁ F η L e T word₁ W amp₁ m₁ ex ξ₁
  let u₂ := actualLiteralOuterLiftEndpoint ctx₂ G η L e T word₂ W amp₂ m₂ ey ξ₂
  have h₁ : Measurable (actualLiteralOuterLiftSymbol ctx₁ c i u₁) :=
    actualLiteralOuterLiftSymbol_measurable ctx₁ c i hq₁ hc hc4 u₁ hη hηc hsupp
      (hm₁.mul ctx₁.rootSpatial_measurable)
      (actualLiteralHighLiftEndpoint_modulation_measurable ctx₁ F η L e T word₁ W amp₁ ex hex ξ₁)
  have h₂ : Measurable (actualLiteralOuterLiftSymbol ctx₂ c i u₂) :=
    actualLiteralOuterLiftSymbol_measurable ctx₂ c i hq₂ hc hc4 u₂ hη hηc hsupp
      (hm₂.mul ctx₂.rootSpatial_measurable)
      (actualLiteralHighLiftEndpoint_modulation_measurable ctx₂ G η L e T word₂ W amp₂ ey hey ξ₂)
  exact shellNamedH_map_equiv ctx₁.measure ctx₂.measure F.symm G.symm X Y hM₁ hM₂ ctx₁.phase ctx₂.phase
    (actualLiteralOuterLiftSymbol ctx₁ c i u₁) (actualLiteralOuterLiftSymbol ctx₂ c i u₂) hΦ₁ hΦ₂ h₁ h₂ d ((2:ℝ)^c) ((2:ℝ)^N)
end
end Falconer
