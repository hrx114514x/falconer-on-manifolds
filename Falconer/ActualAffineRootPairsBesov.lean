import Falconer.ActualAffineOriginalMeasures
import Falconer.ActualRootPairsBesov
open Set MeasureTheory Metric
open scoped ENNReal NNReal
namespace Falconer
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]
variable {d : ℕ}

/-- The new coordinate laws are precisely the pushforwards of the
original Frostman probabilities and their supports. All distance
values in the normalized positive root relation come from the original
compact pair, and the resulting law has exactly the required support. -/
theorem besov_probability_of_actual_affine_root_pairs
    (coord : E≃L[ℝ] (Fin d→ℝ))
    (μ ν : Measure E) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (S T : Set E) (hS : IsCompact S) (hT : IsCompact T)
    (hμS : 0<μ S) (hνT : 0<ν T) (hsep : UniformlySeparated S T)
    (s : ℝ) (hFμ : FrostmanBound μ s) (hFν : FrostmanBound ν s)
    (o : E) (L : E≃L[ℝ] E) (δ : ℝ) (hδ : 0<δ)
    (hSsub : (actualMetricAffineHomeomorph o L).symm '' S⊆closedBall 0 (δ/2))
    (hTsub : (actualMetricAffineHomeomorph o L).symm '' T⊆closedBall 0 (δ/2))
    (phase : E×E→ℝ)
    (J : Set ℝ) (hJ : MeasurableSet J)
    (hJphase : ∀ p∈S×ˢT,phase
      (Prod.map (actualMetricAffineHomeomorph o L).symm (actualMetricAffineHomeomorph o L).symm p)∈J)
    (hlocal : ∀ (C C' : FrostmanCube d) (P Z : Set E),
      IsCompact P → IsCompact Z → Convex ℝ P → Convex ℝ Z → Disjoint P Z →
      P⊆closedBall 0 δ → Z⊆closedBall 0 δ →
      (∀ y∈C.carrier,coord.symm y∈P) → (∀ y∈C'.carrier,coord.symm y∈Z) →
      ∀ (μ' ν' : Measure E), IsProbabilityMeasure μ' → IsProbabilityMeasure ν' →
      μ' Pᶜ=0 → ν' Zᶜ=0 → (μ'.map coord) C.carrier=1 → (ν'.map coord) C'.carrier=1 →
      FrostmanBound μ' s → FrostmanBound ν' s →
      ∃ (Γ : Set (E×E)) (D:E×E→ℝ) (w:ℝ→ℝ) (wmin wmax:ℝ),
        MeasurableSet Γ ∧ Γ⊆P×ˢZ ∧ 0 < (μ'.prod ν') Γ ∧
        Measurable D ∧ (∀ p∈Γ,D p=phase p) ∧ Measurable w ∧ 0<wmin ∧
        (∀ x,wmin≤w x) ∧ (∀ x,w x≤wmax) ∧
          ActualBesovPowerLaw (((((μ'.prod ν').restrict Γ).map D)).withDensity (fun y=>ENNReal.ofReal (w y)))) :
    ∃ β : Measure ℝ, IsProbabilityMeasure β ∧ β Jᶜ=0 ∧ ActualBesovPowerLaw β := by
  let e := actualMetricAffineHomeomorph o L
  let S' := e.symm '' S
  let T' := e.symm '' T
  let μ₀ := μ.map e.symm
  let ν₀ := ν.map e.symm
  have hmS : MeasurableSet S' := (hS.image e.symm.continuous).measurableSet
  have hmT : MeasurableSet T' := (hT.image e.symm.continuous).measurableSet
  have hpS : e.symm ⁻¹' S'=S := by
    ext x
    constructor
    · rintro ⟨y,hy,he⟩
      exact e.symm.injective he ▸ hy
    · exact fun hx => mem_image_of_mem _ hx
  have hpT : e.symm ⁻¹' T'=T := by
    ext x
    constructor
    · rintro ⟨y,hy,he⟩
      exact e.symm.injective he ▸ hy
    · exact fun hx => mem_image_of_mem _ hx
  have hμS' : 0<μ₀ S' := by
    rw [show μ₀=μ.map e.symm from rfl,Measure.map_apply e.symm.continuous.measurable hmS,hpS]
    exact hμS
  have hνT' : 0<ν₀ T' := by
    rw [show ν₀=ν.map e.symm from rfl,Measure.map_apply e.symm.continuous.measurable hmT,hpT]
    exact hνT
  have hsep' : UniformlySeparated S' T' := by
    obtain ⟨η,hη,hηsep⟩ := hsep
    let K := max (1:ℝ≥0) ‖L.toContinuousLinearMap‖₊
    have hK : 0<(K:ℝ) := by positivity
    refine ⟨η/K,div_pos hη hK,?_⟩
    rintro x ⟨x₀,hx,rfl⟩ y ⟨y₀,hy,rfl⟩
    have hh := (actualAffineHomeomorph_lipschitz o L).dist_le_mul (e.symm x₀) (e.symm y₀)
    change dist (e (e.symm x₀)) (e (e.symm y₀)) ≤ (K:ℝ) * dist (e.symm x₀) (e.symm y₀) at hh
    rw [e.apply_symm_apply,e.apply_symm_apply] at hh
    exact (div_le_iff₀ hK).mpr (by simpa [mul_comm] using (hηsep x₀ hx y₀ hy).trans hh)
  have hphase : ∀ p∈S'×ˢT',phase p∈J := by
    rintro ⟨x,y⟩ ⟨⟨x₀,hx,rfl⟩,⟨y₀,hy,rfl⟩⟩
    exact hJphase (x₀,y₀) ⟨hx,hy⟩
  exact besov_probability_of_actual_root_pairs coord μ₀ ν₀ S' T'
    (hS.image e.symm.continuous) (hT.image e.symm.continuous) hμS' hνT' hsep' s
    (actualAffineOriginalLaw_frostman μ hFμ o L) (actualAffineOriginalLaw_frostman ν hFν o L)
    0 δ hδ hSsub hTsub phase J hJ hphase hlocal
end
end Falconer
