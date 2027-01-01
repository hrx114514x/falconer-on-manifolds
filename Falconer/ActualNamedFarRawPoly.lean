import Falconer.ActualNamedFarPoly

open Set MeasureTheory
open scoped ENNReal BigOperators Interval
namespace Falconer
noncomputable section
open Classical
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {d N : ℕ}

/-- Pay the actual original raw pair laws, inserting the exact support
restriction only because the actual stationary coefficients vanish
outside the accepted named relations. -/
theorem actualNamedFar_polynomial_raw_energy
    {I J : Type*} [Fintype I] [Fintype J]
    (n : ℕ) (k : I→ℕ) (l : J→ℕ) :
    ∃ K ≥ (0:ℝ), ∀
      (A : ℕ→ℝ) (q a t i : ℕ)
      (b : OrthonormalBasis (Fin d) ℝ E) (o : E) (C : FrostmanCube d)
      (P₁ Q₁ P₂ Q₂ : List (Fin d→Bool)) (F : FullAnchorTests (SuffixAnchorIndex d) E)
      (w₁ : SuffixParent b o C P₁×SuffixParent b o C Q₁→DirectionSphere E)
      (w₂ : SuffixParent b o C P₂×SuffixParent b o C Q₂→DirectionSphere E)
      (D : E×E→ℝ) (hD : Measurable D) (ρ : Measure E) [IsFiniteMeasure ρ]
      (Cf M V P c S B₁ B₂ Z : ℝ) (hM : 0<M) (hV : 0<V)
      (hP : 0<P) (hc : 0<c) (hS : 1≤S) (hB₁ : 0≤B₁) (hB₂ : 0≤B₂)
      (hwidth : V⁻¹≤Cf*(2:ℝ)^(-(t:ℝ)))
      (hG₁ : MeasurableSet (actualSuffixTestRelation A q a t i F (suffixParentLeaf b o C P₁ N)
        (suffixParentLeaf b o C Q₁ N) w₁))
      (hG₂ : MeasurableSet (actualSuffixTestRelation A q a t i F (suffixParentLeaf b o C P₂ N)
        (suffixParentLeaf b o C Q₂ N) w₂))
      (α β : Measure (E×E)) [IsFiniteMeasure α] [IsFiniteMeasure β]
      (hα : α ≤ ρ.prod ρ) (hβ : β ≤ ρ.prod ρ)
      (Z₁ Z₂ : Set (E×E)) (hZ₁m : MeasurableSet Z₁) (hZ₂m : MeasurableSet Z₂)
      (hZ₁s : Z₁⊆actualNamedFarTestSet (N:=N) A q a t i b o C P₁ Q₁ F w₁)
      (hZ₂s : Z₂⊆actualNamedFarTestSet (N:=N) A q a t i b o C P₂ Q₂ F w₂)
      (hZ₁ : suffixNamedD (N:=N) A q a t i b o C P₁ Q₁ F w₁ D ρ Cf M≤Z)
      (hZ₂ : suffixNamedD (N:=N) A q a t i b o C P₂ Q₂ F w₂ D ρ Cf M≤Z)
      (s₁ : I→ℝ) (s₂ : J→ℝ) (a₁ : E×E→I→ℂ) (a₂ : E×E→J→ℂ)
      (hs₁ : ∀ i,s₁ i=1 ∨ s₁ i= -1) (hs₂ : ∀ j,s₂ j=1 ∨ s₂ j= -1)
      (hz₁ : ∀ x∉Z₁,∀ j,a₁ x j=0) (hz₂ : ∀ y∉Z₂,∀ j,a₂ y j=0)
      (ha : ∀ᵐ p ∂(α.restrict Z₁).prod (β.restrict Z₂), c/P≤D p.1 ∧ c/P≤D p.2 ∧ S^2≤V*D p.1 ∧ S^2≤V*D p.2 ∧
        (∀ i,‖a₁ p.1 i‖≤B₁*S^(k i+k i)) ∧ (∀ j,‖a₂ p.2 j‖≤B₂*S^(l j+l j))),
      (∫⁻ p, ‖actualNamedFarRadialPoly n k l V D s₁ s₂ a₁ a₂ p‖ₑ ∂α.prod β) ≤
        ENNReal.ofReal (K*(B₁*B₂)*(c^(-(n:ℝ))*(V/P)^(-(n:ℝ)))*(M^4*((2:ℝ)^(t-a))⁻¹))*ENNReal.ofReal Z := by
  obtain ⟨K,hK,HK⟩ := actualNamedFar_polynomial_energy (E:=E) (d:=d) (N:=N) n k l
  refine ⟨K,hK,?_⟩
  intro A q a t i b o C P₁ Q₁ P₂ Q₂ F w₁ w₂ D hD ρ _ Cf M V P c S B₁ B₂ Z hM hV hP hc hS hB₁ hB₂
    hwidth hG₁ hG₂ α β _ _ hα hβ Z₁ Z₂ hZ₁m hZ₂m hZ₁s hZ₂s hZ₁ hZ₂ s₁ s₂ a₁ a₂ hs₁ hs₂ hz₁ hz₂ ha
  rw [actualNamedFar_poly_restrict n k l V D s₁ s₂ a₁ a₂ α β Z₁ Z₂ hZ₁m hZ₂m hz₁ hz₂]
  exact HK A q a t i b o C P₁ Q₁ P₂ Q₂ F w₁ w₂ D hD ρ Cf M V P c S B₁ B₂ Z hM hV hP hc hS hB₁ hB₂
    hwidth hG₁ hG₂ (α.restrict Z₁) (β.restrict Z₂)
    (Measure.restrict_mono hZ₁s hα) (Measure.restrict_mono hZ₂s hβ)
    hZ₁ hZ₂ s₁ s₂ a₁ a₂ hs₁ hs₂ ha

end
end Falconer
