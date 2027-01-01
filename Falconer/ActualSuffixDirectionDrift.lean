import Falconer.ActualSuffixPhysicalCellTaylor

open Set Metric
namespace Falconer
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The canonical positive direction of the genuine phase drifts
at most a uniform constant times 2^(a−p) on a witnessed source product. -/
theorem actual_suffix_direction_drift
    (zoom sep cell L : ℝ) (hz : 0<zoom) (hsep : 0<sep) (hcell : 0<cell) (hL : 0≤L)
    (Z : Set E) (C : Set (FixedFrameMorseParameter E)) (w₀ : FixedFrameMorseParameter E → E)
    (hparams : ∀ x∈Z, ∀ y∈Z, x≠y → smoothPatchPhysicalMorseParameter zoom (x,y)∈C)
    (hLip : ∀ p∈C, ∀ p'∈C, dist (w₀ p) (w₀ p') ≤ L*dist p p') :
    ∃ K≥0, ∀ a p : ℕ, ∀ x∈Z, ∀ y∈Z, ∀ x₀∈Z, ∀ y₀∈Z,
      sep*(2:ℝ)^(-(a:ℝ))≤dist y₀ x₀ →
      x≠y → dist x x₀+dist y y₀≤cell*(2:ℝ)^(-(p:ℝ)) →
      dist (w₀ (smoothPatchPhysicalMorseParameter zoom (x,y)))
        (w₀ (smoothPatchPhysicalMorseParameter zoom (x₀,y₀))) ≤ K*(2:ℝ)^((a:ℝ)-p) := by
  let C₀ := zoom⁻¹ + 2/sep
  let K := L*C₀*cell
  have hC₀ : 0≤C₀ := by dsimp [C₀]; positivity
  refine ⟨K,by dsimp [K]; positivity,?_⟩
  intro a p x hx y hy x₀ hx₀ y₀ hy₀ hsy hxy hclose
  let ρ := sep*(2:ℝ)^(-(a:ℝ))
  have hρ : 0<ρ := by dsimp [ρ]; positivity
  have hx₀y₀ : x₀≠y₀ := by
    intro he
    rw [he,dist_self] at hsy
    exact (not_le_of_gt hρ) hsy
  rw [dist_comm]
  have H₁ := hLip _ (hparams x₀ hx₀ y₀ hy₀ hx₀y₀) _ (hparams x hx y hy hxy)
  have H₂ := actualPhysicalMorseParameter_drift hz hρ x₀ y₀ x y hsy hxy
  have hbound : max zoom⁻¹ (2/ρ) ≤ C₀*(2:ℝ)^(a:ℝ) := by
    apply max_le
    · have hpow : 1≤(2:ℝ)^(a:ℝ) := Real.one_le_rpow (by norm_num) (by positivity)
      dsimp [C₀]
      have h0 : 0≤2/sep := by positivity
      nlinarith [mul_le_mul_of_nonneg_left hpow (show 0≤zoom⁻¹ by positivity)]
    · dsimp [ρ,C₀]
      rw [Real.rpow_neg (by norm_num : (0:ℝ)≤2),div_eq_mul_inv,mul_inv_rev,inv_inv]
      have hz0 : 0≤zoom⁻¹*(2:ℝ)^(a:ℝ) := by positivity
      rw [add_mul]
      simp only [div_eq_mul_inv] at *
      nlinarith
  have hcl : dist x₀ x+dist y₀ y≤cell*(2:ℝ)^(-(p:ℝ)) := by
    rw [dist_comm x₀ x,dist_comm y₀ y]; exact hclose
  calc
    _ ≤ L*dist (smoothPatchPhysicalMorseParameter zoom (x₀,y₀))
          (smoothPatchPhysicalMorseParameter zoom (x,y)) := H₁
    _ ≤ L*(max zoom⁻¹ (2/ρ)*(dist x₀ x+dist y₀ y)) := mul_le_mul_of_nonneg_left H₂ hL
    _ ≤ L*(C₀*(2:ℝ)^(a:ℝ)*(cell*(2:ℝ)^(-(p:ℝ)))) := by gcongr
    _ = K*(2:ℝ)^((a:ℝ)-p) := by
      dsimp [K]
      rw [sub_eq_add_neg,Real.rpow_add (by norm_num : (0:ℝ)<2)]
      ring
end
end Falconer
