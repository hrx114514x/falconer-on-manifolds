import Falconer.RenScalarHeWeightedGeneratedFixedWidth

namespace Falconer
noncomputable section
open Classical Set Finset Filter
open scoped Pointwise BigOperators Topology

/-- Actual weighted mixed band with only the real He fat interval.
Physical coordinate bound M stays fixed, so the approximation at
δ/M pays the exact original perturbation. -/
theorem renSliceScalar_weighted_mixed_fixed_width
    {α τ : ℝ} (hα : 0<α) (hτ : 0<τ)
    (hHe : renRealHeFatInterval α) :
    ∃ e : ℝ,0<e ∧ ∃ j : ℕ,∀ C₀ M : ℝ,0<C₀ → 1≤M → ∀ᶠ R : ℝ in atTop,
      ∀ (A : Finset ℝ) (w : ℝ→ℝ),
        (∀ a∈A,0≤w a) → (∑ a∈A,w a)=1 →
        (∀ a∈A,|a|≤R^e) →
        (∀ c r,R⁻¹≤r → r≤1 → renSliceScalarMass A w c r≤C₀*R^e*r^(2*α)) →
        ∀ (d : ℕ) (X Y : Set (RenScalarSpace d)) (K b : ℝ),
          1≤K → X.Nonempty → (∀ x∈X,∀ i,|x i|≤M) →
          renSliceBounded Y → renScalarGood R⁻¹ X K 1 →
          (∀ a∈A,renScalarGood R⁻¹ X K a) →
          ∀ v : ℝ, |v-1|≤R^(-τ) →
            (renBSGBallNum R⁻¹ (X+(v*b) • Y):ℝ) ≤
            renSliceRuzsaCost d^2*renSliceDilationCost d 2^2*
              (renGeneratedIntervalBudget d j K)^2*renBSGBallNum R⁻¹ (X+b • Y) := by
  obtain ⟨e,he,j,H⟩ := renSliceScalar_weighted_generated_fixed_width hα hτ hHe
  refine ⟨e,he,j,?_⟩
  intro C₀ M hC₀ hM
  obtain ⟨δ₀,hδ₀,hgen⟩ := H C₀ M hC₀ hM
  filter_upwards [eventually_ge_atTop (1:ℝ), eventually_ge_atTop δ₀⁻¹,
    (tendsto_rpow_atTop hτ).eventually_ge_atTop (2:ℝ)] with R hR hRδ hlarge
  intro A w hw ht hA hF d X Y K b hK hX hXb hY h1 hgood v hv
  have hR0 : 0<R := by linarith
  have hδ : 0<R⁻¹ := by positivity
  have hδ1 : R⁻¹≤1 := (inv_le_one₀ hR0).mpr hR
  have hδsmall : R⁻¹≤δ₀ := (inv_le_iff_one_le_mul₀ hR0).mpr (by
    have H := mul_le_mul_of_nonneg_right hRδ hδ₀.le
    rw [inv_mul_cancel₀ hδ₀.ne'] at H
    simpa [mul_comm] using H)
  have hr : 0≤R^(-τ) := by positivity
  have hr2 : R^(-τ)≤(1:ℝ)/2 := by
    rw [Real.rpow_neg hR0.le,inv_eq_one_div]
    exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) hlarge
  have hRp (p : ℝ) : (R⁻¹)^p=R^(-p) := by rw [Real.inv_rpow hR0.le,Real.rpow_neg hR0.le]
  apply renGenerated_mixed_interval hδ hδ1 hK hM hr hr2 X Y hX hXb hY h1
    (insert 1 (A:Set ℝ)) _ j _ b v hv
  · intro a ha
    rcases Set.mem_insert_iff.mp ha with h|h
    · rwa [h]
    · exact hgood a h
  · intro z hz
    apply hgen R⁻¹ hδ hδsmall A w hw ht
    · intro a ha
      rw [hRp,neg_neg]
      exact hA a ha
    · intro c r hr hr1
      rw [hRp,neg_neg]
      exact hF c r hr hr1
    · rwa [hRp]

end
end Falconer
