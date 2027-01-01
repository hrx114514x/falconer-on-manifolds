import Falconer.RenBadIsometry
import Falconer.RadialMiddleNumeric

/-! Transport the entire actual normalized bad-law input through an
isometry at the same dyadic scale, with no extra constants. -/
namespace Falconer
noncomputable section
open Set Metric MeasureTheory
open scoped ENNReal
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
  [MeasurableSpace F] [BorelSpace F] [SecondCountableTopology F]

theorem renBadIsometry_normalized_inputs
    (e : E ≃ₗᵢ[ℝ] F) (α σ : Measure E) [IsProbabilityMeasure α] [IsProbabilityMeasure σ]
    (G : Finset E) (m M : ℕ) (δ R₀ q t κ η width : ℝ) (mass : ℝ≥0∞)
    (hα : α (closedBall (0:E) R₀)ᶜ=0)
    (hσ : σ (renBadDirections α G m width mass∩sphere (0:E) 1)ᶜ=0)
    (hp : ∀ v r, δ≤r → r≤1 → α (closedBall v r)≤ENNReal.ofReal (δ^(-η)*r^t))
    (hcap : ∀ v r, δ≤r → r≤1 → σ (closedBall v r)≤ENNReal.ofReal (δ^(-η)*r^q))
    (hplane : ∀ W : Submodule ℝ E, Module.finrank ℝ W=M → ∀ r, δ≤r → r≤1 →
      σ {v | ‖Wᗮ.orthogonalProjection v‖≤r}≤ENNReal.ofReal (δ^(-η)*r^κ)) :
    letI := Classical.decEq F
    let α' := α.map e
    let σ' := σ.map e
    let G' := G.image e
    IsProbabilityMeasure α' ∧ IsProbabilityMeasure σ' ∧ G'.card=G.card ∧
    α' (closedBall (0:F) R₀)ᶜ=0 ∧
    σ' (renBadDirections α' G' m width mass∩sphere (0:F) 1)ᶜ=0 ∧
    (∀ v r, δ≤r → r≤1 → α' (closedBall v r)≤ENNReal.ofReal (δ^(-η)*r^t)) ∧
    (∀ v r, δ≤r → r≤1 → σ' (closedBall v r)≤ENNReal.ofReal (δ^(-η)*r^q)) ∧
    (∀ W : Submodule ℝ F, Module.finrank ℝ W=M → ∀ r, δ≤r → r≤1 →
      σ' {v | ‖Wᗮ.orthogonalProjection v‖≤r}≤ENNReal.ofReal (δ^(-η)*r^κ)) := by
  classical
  let α' := α.map e
  let σ' := σ.map e
  let G' := G.image e
  haveI : IsProbabilityMeasure α' := isProbabilityMeasure_map e.continuous.measurable.aemeasurable
  haveI : IsProbabilityMeasure σ' := isProbabilityMeasure_map e.continuous.measurable.aemeasurable
  refine ⟨inferInstance,inferInstance,Finset.card_image_of_injective G e.injective,?_,?_,?_,?_,?_⟩
  · change (α.map e) _ = _
    rw [Measure.map_apply e.continuous.measurable isClosed_closedBall.measurableSet.compl,
      preimage_compl,renIsometry_ball_preimage,e.symm.map_zero]
    exact hα
  · change (σ.map e) _ = _
    rw [Measure.map_apply e.continuous.measurable
      ((renBadDirections_measurable α' G' m width mass).inter isClosed_sphere.measurableSet).compl,
      preimage_compl,preimage_inter,renBadDirections_isometry_preimage,renIsometry_sphere_preimage]
    exact hσ
  · intro v r hr hr1
    change (α.map e) _ ≤ _
    rw [Measure.map_apply e.continuous.measurable isClosed_closedBall.measurableSet,renIsometry_ball_preimage]
    exact hp _ _ hr hr1
  · intro v r hr hr1
    change (σ.map e) _ ≤ _
    rw [Measure.map_apply e.continuous.measurable isClosed_closedBall.measurableSet,renIsometry_ball_preimage]
    exact hcap _ _ hr hr1
  · intro W hW r hr hr1
    change (σ.map e) _ ≤ _
    have hm : MeasurableSet {v : F | ‖Wᗮ.orthogonalProjection v‖≤r} :=
      measurableSet_le Wᗮ.orthogonalProjection.continuous.norm.measurable measurable_const
    rw [Measure.map_apply e.continuous.measurable hm,renIsometry_plane_preimage]
    exact hplane _ ((LinearEquiv.finrank_map_eq e.symm.toLinearEquiv W).trans hW) r hr hr1

end
end Falconer
