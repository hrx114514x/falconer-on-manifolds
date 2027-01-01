import Falconer.RadialActualOneScalePayment

/-! Outer contact estimates need only hold at surviving class witnesses.
The parent comparison law nevertheless contains the entire original
class in that parent. Taking the witness marginal restriction *only*
in the integration, and charging the full original parent mass, is
essential after the light-child / thin-class deletions. -/
namespace Falconer
noncomputable section
open Set MeasureTheory Metric
open scoped ENNReal
variable {X P E : Type*} [MeasurableSpace X] [MeasurableSpace P]
  [MeasurableSpace E] [PseudoMetricSpace E] [BorelSpace E] [SecondCountableTopology E]

theorem radialActualParent_outer_on_witnesses (μ : Measure X) (ν : Measure P)
    [IsFiniteMeasure μ] [SFinite ν] (C Q W : Set X)
    (hC : MeasurableSet C) (hQ : MeasurableSet Q) (hW : MeasurableSet W)
    (Γ : Set (X × P)) (hΓ : MeasurableSet Γ) (hΓW : Γ ⊆ Prod.fst ⁻¹' W)
    (π : P × X → E) (hπ : Measurable π)
    (r : ℝ) {I : Type*} (s : Finset I) (Ann : X → I → Set X) (Ball : X → Set X)
    (R q u v e l θ : ℝ) (hR : 1 ≤ R) (he : 0 ≤ e) (w : I → ℝ)
    (hcount : (s.card : ℝ)+1 ≤ R^(θ/2-e-l)) (hν : ν univ ≤ 1)
    (hdata : ∀ᵐ z ∂μ.restrict ((C∩Q)∩W),
      (∀ i, MeasurableSet (Ann z i)) ∧ MeasurableSet (Ball z) ∧
      (Q ⊆ Ball z ∪ ⋃ i ∈ s, Ann z i) ∧
      (∀ i ∈ s, ∀ y ∈ Ann z i, (ν.restrict (Prod.mk z ⁻¹' Γ))
        {p | y ∈ Q ∧ dist (π (p,z)) (π (p,y)) ≤ r} ≤ ENNReal.ofReal (R^(-q*(v-w i)+e))) ∧
      (∀ i ∈ s, radialActualParentLaw μ C Q (Ann z i) ≤ ENNReal.ofReal (R^(-q*(w i-u)+l))) ∧
      (radialActualParentLaw μ C Q (Ball z) ≤ ENNReal.ofReal (R^(-q*(v-u)+l)))) :
    (μ.prod ν) (radialActualBadParent μ C Q Γ π r (ENNReal.ofReal (R^(-q*(v-u)+θ)))) ≤
      ENNReal.ofReal (R^(-θ/2)) * (μ.restrict C) Q := by
  let a := ENNReal.ofReal (R^(-q*(v-u)+θ))
  let ε := ENNReal.ofReal (R^(-θ/2))
  let ρ := radialActualParentLaw μ C Q
  let S := Γ ∩ {zp | a < ρ {y | y ∈ Q ∧ dist (π (zp.2,zp.1)) (π (zp.2,y)) ≤ r}}
  have hscoreeq (z : X × P) :
      ρ {y | dist (π (z.2,z.1)) (π (z.2,y)) ≤ r} =
      ρ {y | y ∈ Q ∧ dist (π (z.2,z.1)) (π (z.2,y)) ≤ r} := by
    dsimp [ρ]
    rw [radialActualParentLaw_apply μ C Q hQ,radialActualParentLaw_apply μ C Q hQ]
    congr 2
    ext y
    simp [and_assoc]
  have hS : MeasurableSet S := by
    apply hΓ.inter
    simp_rw [← hscoreeq]
    exact measurableSet_lt measurable_const (RadialOuterContact.contact_score_measurable ρ π hπ r)
  have hp := RadialOuterContact.actual_outer_pair_payment (μ.restrict ((C∩Q)∩W)) ν
    ρ Γ hΓ π hπ r Q hQ s Ann Ball R q u v e l θ hR he w hcount hν hdata
  change ((μ.restrict ((C∩Q)∩W)).prod ν) S ≤ ε * (μ.restrict ((C∩Q)∩W)) univ at hp
  have hμbound : (μ.restrict ((C∩Q)∩W)) univ ≤ (μ.restrict C) Q := by
    rw [Measure.restrict_apply_univ,Measure.restrict_apply hQ,inter_comm Q C]
    exact measure_mono inter_subset_left
  have hp' := hp.trans (mul_le_mul_left' hμbound ε)
  rw [Measure.restrict_prod_eq_prod_univ,Measure.restrict_apply hS] at hp'
  have heq : radialActualBadParent μ C Q Γ π r a = S ∩ (((C∩Q)∩W) ×ˢ univ) := by
    ext zp
    constructor
    · intro hz
      have hzw : zp.1 ∈ W := hΓW hz.1.1
      refine ⟨?_,⟨⟨hz.1.2,hzw⟩,mem_univ _⟩⟩
      refine ⟨hz.1.1,?_⟩
      change a < ρ {y | y ∈ Q ∧ dist (π (zp.2,zp.1)) (π (zp.2,y)) ≤ r}
      rw [← hscoreeq zp]
      simpa [ρ,radialActualParentLaw_apply μ C Q hQ] using hz.2
    · intro hz
      obtain ⟨⟨hΓ,hscore⟩,⟨⟨hCQ,hW⟩,_⟩⟩ := hz
      refine ⟨⟨hΓ,hCQ⟩,?_⟩
      change a < ρ {y | y ∈ Q ∧ dist (π (zp.2,zp.1)) (π (zp.2,y)) ≤ r} at hscore
      rw [← hscoreeq zp] at hscore
      simpa [ρ,radialActualParentLaw_apply μ C Q hQ] using hscore
  rw [heq]
  exact hp'

end
end Falconer
