import Falconer.ActualOuterFibreMarkov
open Set MeasureTheory Metric
open scoped ENNReal
namespace Falconer
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Actual prepared radial cap in the exact physical shell power notation
of the projection and parallel Markov payments. Both original fibres
retain their unnormalized masses. -/
theorem actualLiteral_prepared_sphere_caps
    (μ ν:Measure E) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (G:Set (E×E)) (hG:MeasurableSet G) (w:E×E→DirectionSphere E) (hw:Measurable w)
    (N:ℕ) (S σ:ℝ)
    (hcap:radialCapEstimate
      (radialOriginalPinTest μ ν (fun x y=>(w (x,y):E)) (fun y x=>(w (x,y):E))) G S σ N) :
    let R := (2:ℝ)^N
    (∀ x, originalSphereFibre ν G w x univ≤1 ∧
      ∀ (u : DirectionSphere E) (r : ℝ), R⁻¹ ≤ r → r ≤ 1 → originalSphereFibre ν G w x (closedBall u r)≤ENNReal.ofReal (R^σ*r^S)) ∧
    (∀ y, originalSphereFibre μ (Prod.swap ⁻¹' G) (fun p=>w p.swap) y univ≤1 ∧
      ∀ (u : DirectionSphere E) (r : ℝ), R⁻¹ ≤ r → r ≤ 1 → originalSphereFibre μ (Prod.swap ⁻¹' G) (fun p=>w p.swap) y (closedBall u r)≤ENNReal.ofReal (R^σ*r^S)) := by
  let R := (2:ℝ)^N
  have hr : radialDepthRadius N = R⁻¹ := by
    unfold radialDepthRadius R
    rw [Real.rpow_neg (by norm_num : (0:ℝ)≤2),Real.rpow_natCast]
  have he : (2:ℝ)^(σ*(N:ℝ))=R^σ := by
    unfold R
    rw [←Real.rpow_natCast (2:ℝ) N,←Real.rpow_mul (by norm_num : (0:ℝ)≤2),mul_comm]
  obtain ⟨H₁,H₂⟩ := originalSphereFibre_two_sided_cap μ ν G hG w hw N S σ hcap
  dsimp only
  constructor
  · intro x
    refine ⟨originalSphereFibre_univ_le ν G w hw x,?_⟩
    intro u r h₁ h₂
    rw [←he]
    exact H₁ x u r (hr.trans_le h₁) h₂
  · intro y
    refine ⟨originalSphereFibre_univ_le μ (Prod.swap ⁻¹' G) (fun p=>w p.swap) (hw.comp measurable_swap) y,?_⟩
    intro u r h₁ h₂
    rw [←he]
    exact H₂ y u r (hr.trans_le h₁) h₂
end
end Falconer
