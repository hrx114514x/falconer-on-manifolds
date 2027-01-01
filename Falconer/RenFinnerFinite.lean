import Falconer.RenFinnerProbability

/-! Exact normalization for finite rectangular boxes. The lost
coordinate's full mass cancels from Finner, with no scale-dependent
factor remaining. -/
namespace Falconer
noncomputable section
open Set MeasureTheory
open scoped ENNReal BigOperators
open Classical

variable {X : Type*} [MeasurableSpace X]

theorem renPiMeasure_smul (μ : Measure X) [IsFiniteMeasure μ]
    (c : ℝ≥0∞) (hc : c < ⊤) (n : ℕ) :
    renPiMeasure (c • μ) n = c^n • renPiMeasure μ n := by
  letI : IsFiniteMeasure (c • μ) :=
    ⟨by rw [Measure.smul_apply,smul_eq_mul]; exact ENNReal.mul_lt_top hc (measure_lt_top μ _)⟩
  apply Measure.pi_eq
  intro s hs
  simp only [Measure.smul_apply,smul_eq_mul,Measure.pi_pi,Finset.prod_mul_distrib,
    Finset.prod_const,Finset.card_univ,Fintype.card_fin]

/-- Unnormalized Finner on a finite product: if each full-coordinate
integral is at most the mass of the one missing coordinate times its
projected charge A_i, that mass cancels exactly from the final bound. -/
theorem renFinner_finite (μ : Measure X) [IsFiniteMeasure μ]
    (hμ : 0 < μ univ) (x₀ : X) (n : ℕ)
    (f : Fin (n+2) → (Fin (n+2) → X) → ℝ≥0∞)
    (hf : ∀ i, Measurable (f i))
    (hi : ∀ i, renMissingCoord (f i) i)
    (A : Fin (n+2) → ℝ≥0∞)
    (hA : ∀ i, (∫⁻ x, f i x ∂renPiMeasure μ (n+2)) ≤ μ univ * A i) :
    (∫⁻ x, ∏ i, f i x ^ (1/((n:ℝ)+1)) ∂renPiMeasure μ (n+2)) ≤
      ∏ i, A i ^ (1/((n:ℝ)+1)) := by
  let c := (μ univ)⁻¹
  have hc : c < ⊤ := ENNReal.inv_lt_top.mpr hμ
  have hc0 : c ≠ 0 := ENNReal.inv_ne_zero.mpr (measure_ne_top μ _)
  have hcancel : c*(μ univ) = 1 := ENNReal.inv_mul_cancel hμ.ne' (measure_ne_top μ _)
  let ν := c • μ
  letI : IsProbabilityMeasure ν := ⟨by rw [Measure.smul_apply,smul_eq_mul]; exact hcancel⟩
  let p : ℝ := 1/((n:ℝ)+1)
  have hp : 0 ≤ p := by positivity
  have hp' : ((n+1:ℕ):ℝ)*p = 1 := by dsimp [p]; push_cast; field_simp
  have hfin : c^(n+2) ≠ ⊤ := ENNReal.pow_ne_top hc.ne
  have hne : c^(n+2) ≠ 0 := ENNReal.pow_ne_zero hc0 _
  have h := renFinner_probability ν x₀ n f hf hi
  change (∫⁻ x, ∏ i, f i x^p ∂renPiMeasure (c • μ) (n+2)) ≤
    ∏ i, (∫⁻ x, f i x ∂renPiMeasure (c • μ) (n+2))^p at h
  simp only [renPiMeasure_smul μ c hc,lintegral_smul_measure,smul_eq_mul] at h
  change (∫⁻ x, ∏ i, f i x^p ∂renPiMeasure μ (n+2)) ≤ ∏ i, A i^p
  apply (ENNReal.mul_le_mul_left hne hfin).mp
  apply h.trans
  have hterm (i : Fin (n+2)) :
      (c^(n+2)*(∫⁻ x, f i x ∂renPiMeasure μ (n+2)))^p ≤ c*(A i)^p := by
    apply (ENNReal.rpow_le_rpow (mul_le_mul_left' (hA i) _) hp).trans
    have he : c^(n+2)*(μ univ * A i) = c^(n+1)*A i := by
      rw [show n+2 = (n+1)+1 by omega,pow_succ,mul_assoc,← mul_assoc c (μ univ) (A i),hcancel,one_mul]
    rw [he,ENNReal.mul_rpow_of_nonneg _ _ hp,← ENNReal.rpow_natCast,← ENNReal.rpow_mul,hp',ENNReal.rpow_one]
  calc
    _ ≤ ∏ i, c*(A i)^p := Finset.prod_le_prod' fun i _ => hterm i
    _ = _ := by rw [Finset.prod_mul_distrib]; simp

end
end Falconer
