import Falconer.ActualRetainedEnergy
import Falconer.ActualBScaleBudget

/-! Combine the retained normalized child-energy estimate with one
arbitrary-power discarded-label error. Cap count appears only in the
discarded-label loss, not in the retained degree or energy. -/
open MeasureTheory
open scoped ComplexConjugate BigOperators
namespace Falconer
noncomputable section

theorem actual_graph_energy_power_assembly
    {Z L κ : Type*} [MeasurableSpace Z] (μ : Measure Z)
    (s : Finset L) (caps : Finset κ)
    (Adj : κ → L → L → Prop) [∀ c, DecidableRel (Adj c)]
    (hsym : ∀ c, Symmetric (Adj c)) (degree : ℕ)
    (hdeg : ∀ c ∈ caps, ∀ i ∈ s, (s.filter (Adj c i)).card ≤ degree)
    (U : L → Z → ℂ) (w : κ → Z → ℝ) (F : Z → ℂ)
    (hw : ∀ x c, c ∈ caps → 0 ≤ w c x)
    (hpart : ∀ x, ∑ c ∈ caps, w c x = 1)
    (hchild : ∀ i ∈ s, Integrable (fun x => ‖U i x‖^2) μ)
    (hedge : ∀ c ∈ caps, ∀ i ∈ s, ∀ j ∈ s,
      Integrable (fun x => (w c x : ℂ)*(U i x*conj (U j x))) μ)
    (loss : κ → L → L → ℝ)
    {R I₁ I₂ dstep A₁ A₂ k₁ k₂ lossC lossD H childScale : ℝ}
    (hR : 1 ≤ R) (hH : 0 ≤ H) (hcs : 0 < childScale)
    (hcount : (s.card:ℝ) ≤ R^(I₁+I₂+lossC))
    (hdegree : (degree:ℝ) ≤ R^(min k₁ k₂+lossD))
    (h₁ : A₁ = I₁-dstep/2) (h₂ : A₂ = I₂-dstep/2)
    (hsplit : ∀ x, F x = ((R^(-I₁)*R^(-I₂) : ℝ) : ℂ) * ∑ i ∈ s, U i x)
    (hMax : ∀ i ∈ s, childScale*(∫ x, ‖U i x‖^2 ∂μ) ≤ H)
    {q C K T σ : ℝ} (hq : 0 ≤ q) (hC : 0 < C)
    (hcontract : q ≤ C*R^(-26*σ)) (J : ℕ)
    (hbudget : K+T ≤ (26*σ)*(J:ℝ))
    (herror : ∀ c ∈ caps, ∀ i ∈ s, ∀ j ∈ s.filter (fun j => ¬Adj c i j),
      ‖∫ x, (w c x : ℂ)*(U i x*conj (U j x)) ∂μ‖ ≤ loss c i j*q^J)
    (hLoss : ((R^(-I₁)*R^(-I₂))^2*R^dstep*childScale) *
      ∑ c ∈ caps, ∑ i ∈ s, ∑ j ∈ s.filter (fun j => ¬Adj c i j), loss c i j ≤ R^K) :
    (R^dstep*childScale)*(∫ x, ‖F x‖^2 ∂μ) ≤
      R^(-(A₁+A₂)+min k₁ k₂+lossC+lossD)*H + C^J*R^(-T) := by
  let scale := (R^(-I₁)*R^(-I₂))^2*R^dstep*childScale
  have hscale : 0 ≤ scale := by dsimp [scale]; positivity
  have H' := retained_graph_energy_model μ s caps Adj hsym degree hdeg U w F
    hw hpart hchild hedge (fun c i j => loss c i j*q^J) herror
    (show 0 < R by linarith) hH hcs hcount hdegree h₁ h₂ hsplit hMax
  refine H'.trans ?_
  apply add_le_add_left
  simp only [← Finset.sum_mul]
  change scale*((∑ c ∈ caps, ∑ i ∈ s, ∑ j ∈ s.filter (fun j => ¬Adj c i j), loss c i j)*q^J) ≤ _
  calc
    _ = (scale*(∑ c ∈ caps, ∑ i ∈ s, ∑ j ∈ s.filter (fun j => ¬Adj c i j), loss c i j))*q^J := by ring
    _ ≤ R^K*q^J := mul_le_mul_of_nonneg_right hLoss (pow_nonneg hq _)
    _ = q^J*R^K := mul_comm ..
    _ ≤ _ := rejectionCombined_power_gain hR hq hC hcontract J hbudget

end
end Falconer
