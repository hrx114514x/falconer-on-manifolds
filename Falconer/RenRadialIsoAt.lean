import Falconer.RenBadIsometryInputs

/-! Package the exact normalized-law profiles without introducing
new loss parameters. The actual contradiction is invariant under
an orthonormal coordinate equivalence. -/
namespace Falconer
noncomputable section
open Set Metric MeasureTheory
open scoped ENNReal
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
  [MeasurableSpace F] [BorelSpace F] [SecondCountableTopology F]

def RenNormalizedBadProfile
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [SecondCountableTopology V]
    (α σ : Measure V) (G : Finset V) (m M : ℕ) (δ R₀ q t κ η width : ℝ) (mass : ℝ≥0∞) : Prop :=
  IsProbabilityMeasure α ∧ IsProbabilityMeasure σ ∧
  α (closedBall (0:V) R₀)ᶜ=0 ∧
  σ (renBadDirections α G m width mass∩sphere (0:V) 1)ᶜ=0 ∧
  (∀ v r, δ≤r → r≤1 → α (closedBall v r)≤ENNReal.ofReal (δ^(-η)*r^t)) ∧
  (∀ v r, δ≤r → r≤1 → σ (closedBall v r)≤ENNReal.ofReal (δ^(-η)*r^q)) ∧
  (∀ W : Submodule ℝ V, Module.finrank ℝ W=M → ∀ r, δ≤r → r≤1 →
    σ {v | ‖Wᗮ.orthogonalProjection v‖≤r}≤ENNReal.ofReal (δ^(-η)*r^κ))

theorem RenNormalizedBadProfile.map_isometry
    (e : E ≃ₗᵢ[ℝ] F) (α σ : Measure E) (G : Finset E) (m M : ℕ)
    (δ R₀ q t κ η width : ℝ) (mass : ℝ≥0∞)
    (h : RenNormalizedBadProfile α σ G m M δ R₀ q t κ η width mass) :
    letI := Classical.decEq F
    RenNormalizedBadProfile (α.map e) (σ.map e) (G.image e) m M δ R₀ q t κ η width mass := by
  classical
  obtain ⟨hα,hσ,ha,hs,hp,hcap,hplane⟩ := h
  letI : IsProbabilityMeasure α := hα
  letI : IsProbabilityMeasure σ := hσ
  obtain ⟨hα',hσ',_,ha',hs',hp',hcap',hplane'⟩ := renBadIsometry_normalized_inputs e α σ G m M
    δ R₀ q t κ η width mass ha hs hp hcap hplane
  exact ⟨hα',hσ',ha',hs',hp',hcap',hplane'⟩

theorem renNormalizedBadProfile_impossible_isometry
    (e : E ≃ₗᵢ[ℝ] F) (α σ : Measure E) (G : Finset E) (m M : ℕ)
    (δ R₀ q t κ η width : ℝ) (mass : ℝ≥0∞)
    (hno : ∀ α' σ' : Measure F, ∀ G' : Finset F,
      RenNormalizedBadProfile α' σ' G' m M δ R₀ q t κ η width mass → False)
    (h : RenNormalizedBadProfile α σ G m M δ R₀ q t κ η width mass) : False := by
  classical
  let G' : Finset F := @Finset.image E F (Classical.decEq F) e G
  have hm := RenNormalizedBadProfile.map_isometry e α σ G m M δ R₀ q t κ η width mass h
  exact hno (α.map e) (σ.map e) G' hm

end
end Falconer
