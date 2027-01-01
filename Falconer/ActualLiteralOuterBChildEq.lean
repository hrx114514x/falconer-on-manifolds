import Falconer.ActualLiteralOuterNormalizedH
import Falconer.ActualLiteralOuterClassTransport
open Set MeasureTheory Metric
open scoped ENNReal ContDiff
namespace Falconer
noncomputable section
variable {E V H : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] [SecondCountableTopology V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H] [MeasurableSpace H] [BorelSpace H]
  {d N:ℕ}
/-- The exact B child H of the normalized outer A word symbols is
the original canonical physical mixed H, even if the normalized
actual phase identity is established only on the measured class. -/
theorem actualLiteralOuter_B_child_eq
    (ctx₁ ctx₂:ActualLiteralNamedContext E d N) (c i:ℕ)
    (hq₁:0<ctx₁.q) (hq₂:0<ctx₂.q) (hc:c≤N) (hc4:4*c≤N)
    (F G Fn Gn:E≃ᵐ E) (a:ℝ) (hF:∀ x,F x=a • Fn x) (hG:∀ x,G x=a • Gn x)
    (K₁ K₂ S:Set E) (hK₁:MeasurableSet K₁) (hK₂:MeasurableSet K₂)
    (hAE₁:∀ᵐ x ∂ctx₁.measure,x∈K₁) (hAE₂:∀ᵐ x ∂ctx₂.measure,x∈K₂)
    (hS₁:∀ x∈F.symm '' K₁,Fn x∈S) (hS₂:∀ x∈G.symm '' K₂,Gn x∈S)
    (P Q:List (Fin d→Bool))
    (hM₁:0<ctx₁.mass c) (hM₂:0<ctx₂.mass c)
    (hΦ₁:Measurable ctx₁.phase) (hΦ₂:Measurable ctx₂.phase)
    (Ψ₁ Ψ₂:E×E→ℝ)
    (hΨ₁:∀ q:DirectionSphere E,∀ x∈F.symm '' K₁,Ψ₁ (q,x)=ctx₁.phase (q,F x))
    (hΨ₂:∀ q:DirectionSphere E,∀ y∈G.symm '' K₂,Ψ₂ (q,y)=ctx₂.phase (q,G y))
    (η:E→ℝ) (hη:ContDiff ℝ ∞ η) (hηc:HasCompactSupport η)
    (L:(ℝ×V)≃L[ℝ] E) (pole:E) (T:V→ₗᵢ[ℝ] E)
    (hsupp:tsupport η⊆{q|0<(L.symm q).1})
    (word₁ word₂:List (Fin (Module.finrank ℝ V))) (W amp₁ amp₂:ℝ)
    (m₁ m₂:E→ℂ) (hm₁:Measurable m₁) (hm₂:Measurable m₂)
    (ex ey:E→H) (hex:Measurable ex) (hey:Measurable ey) (ξ₁ ξ₂:H)
    (hamp₁:0<amp₁) (hamp₂:0<amp₂) :
    let X := F.symm '' K₁
    let Y := G.symm '' K₂
    let u₁ := actualLiteralOuterLiftEndpoint ctx₁ F η L pole T word₁ W amp₁ m₁ ex ξ₁
    let u₂ := actualLiteralOuterLiftEndpoint ctx₂ G η L pole T word₂ W amp₂ m₂ ey ξ₂
    let b₁ := fun z=>amp₁⁻¹ • shellGraphCarrier ex ξ₁
      (shellActualSphereLift η L pole T word₁
        (fun z => m₁ (F z.1)*(actualOuterPhysicalEndpointMask N ctx₁.basis ctx₁.origin ctx₁.cube ctx₁.profile
          ctx₁.q c i ctx₁.tests ctx₁.pole (F z.1,z.2):ℂ)) W) z
    let b₂ := fun z=>amp₂⁻¹ • shellGraphCarrier ey ξ₂
      (shellActualSphereLift η L pole T word₂
        (fun z => m₂ (G z.1)*(actualOuterPhysicalEndpointMask N ctx₂.basis ctx₂.origin ctx₂.cube ctx₂.profile
          ctx₂.q c i ctx₂.tests ctx₂.pole (G z.1,z.2):ℂ)) W) z
    shellNamedH (ctx₁.measure.map F.symm) (ctx₂.measure.map G.symm)
      (shellGraphOriginalChild S Fn X (bCanonicalCell ctx₁.basis ctx₁.origin ctx₁.cube a
        (shellGraphNormalizedParent S Fn X) P))
      (shellGraphOriginalChild S Gn Y (bCanonicalCell ctx₂.basis ctx₂.origin ctx₂.cube a
        (shellGraphNormalizedParent S Gn Y) Q))
      (ctx₁.mass c) (ctx₂.mass c) Ψ₁ Ψ₂ b₁ b₂ d ((2:ℝ)^c) ((2:ℝ)^N) =
    shellNamedH ctx₁.measure ctx₂.measure (SuffixParent ctx₁.basis ctx₁.origin ctx₁.cube P)
      (SuffixParent ctx₂.basis ctx₂.origin ctx₂.cube Q)
      (ctx₁.mass c) (ctx₂.mass c) ctx₁.phase ctx₂.phase
      (actualLiteralOuterLiftSymbol ctx₁ c i u₁) (actualLiteralOuterLiftSymbol ctx₂ c i u₂)
      d ((2:ℝ)^c) ((2:ℝ)^N) := by
  dsimp only
  rw [actualLiteralOuter_normalized_child_eq F Fn a hF K₁ S hS₁ ctx₁.basis ctx₁.origin ctx₁.cube P,
      actualLiteralOuter_normalized_child_eq G Gn a hG K₂ S hS₂ ctx₂.basis ctx₂.origin ctx₂.cube Q]
  let X := SuffixParent ctx₁.basis ctx₁.origin ctx₁.cube P∩K₁
  let Y := SuffixParent ctx₂.basis ctx₂.origin ctx₂.cube Q∩K₂
  have hX : MeasurableSet X := (suffixPhysicalCube_measurable _ _ _).inter hK₁
  have hY : MeasurableSet Y := (suffixPhysicalCube_measurable _ _ _).inter hK₂
  refine (shellNamedH_congr_class _ _ (F.symm '' X) (G.symm '' Y)
    (F.symm.measurableSet_image.mpr hX) (G.symm.measurableSet_image.mpr hY) _ _ Ψ₁ Ψ₂
    (fun z=>ctx₁.phase (z.1,F z.2)) (fun z=>ctx₂.phase (z.1,G z.2)) _ _ _ _ ?_ ?_
    (fun _ _ _=>rfl) (fun _ _ _=>rfl) d ((2:ℝ)^c) ((2:ℝ)^N)).trans ?_
  · intro q x hx
    exact hΨ₁ q x (Set.image_mono inter_subset_right hx)
  · intro q x hx
    exact hΨ₂ q x (Set.image_mono inter_subset_right hx)
  · rw [actualLiteralOuter_normalizedH_eq ctx₁ ctx₂ c i hq₁ hq₂ hc hc4 F G X Y hM₁ hM₂ hΦ₁ hΦ₂
      η hη hηc L pole T hsupp word₁ word₂ W amp₁ amp₂ m₁ m₂ hm₁ hm₂ ex ey hex hey ξ₁ ξ₂ hamp₁ hamp₂]
    exact (shellNamedH_original_class_inter ctx₁.measure ctx₂.measure _ _ K₁ K₂ hAE₁ hAE₂ _ _ _ _ _ _ _ _ _).symm
end
end Falconer
