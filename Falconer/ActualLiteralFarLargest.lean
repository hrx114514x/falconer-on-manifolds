import Falconer.ActualLiteralNamedFarBandGeometry
open Set Metric
namespace Falconer
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- On every original far band, the larger intrinsic distance is
large enough for the actual stationary expansion, even if the other
pair is diagonal or much smaller. -/
theorem actualFarLargest_child_lower (D : E×E→ℝ) {c : ℝ} (hc : 0<c)
    (a j : ℕ) (haj : a≤j) (z:(E×E)×(E×E)) (hz : z∈actualFarDyadicBand j)
    (hD₁ : c*dist z.1.1 z.1.2≤D z.1) (hD₂ : c*dist z.2.1 z.2.2≤D z.2) :
    c/4/(2:ℝ)^(actualFarBandChildDepth a j) ≤ max (D z.1) (D z.2) := by
  have hpow : (2:ℝ)^(-(actualFarBandChildDepth a j:ℝ))≤(2:ℝ)^(-(j:ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (neg_le_neg (by exact_mod_cast
      (show j≤actualFarBandChildDepth a j by exact le_max_right _ _)))
  have hscale : c/4/(2:ℝ)^(actualFarBandChildDepth a j)≤c*(2:ℝ)^(-((j+1:ℕ):ℝ)) := by
    calc
      _ = c/4*(2:ℝ)^(-(actualFarBandChildDepth a j:ℝ)) := by
        rw [Real.rpow_neg (by norm_num),Real.rpow_natCast,div_eq_mul_inv]
      _ ≤ c/4*(2:ℝ)^(-(j:ℝ)) := mul_le_mul_of_nonneg_left hpow (by positivity)
      _ ≤ _ := by
        rw [actualFarDyadic_succ j]
        have H : 0≤(2:ℝ)^(-((j+1:ℕ):ℝ)) := by positivity
        nlinarith
  have hbig : (2:ℝ)^(-((j+1:ℕ):ℝ)) < max (dist z.1.1 z.1.2) (dist z.2.1 z.2.2) := hz.1
  have hmd : c*max (dist z.1.1 z.1.2) (dist z.2.1 z.2.2) ≤ max (D z.1) (D z.2) := by
    rcases le_total (dist z.1.1 z.1.2) (dist z.2.1 z.2.2) with h|h
    · rw [max_eq_right h]; exact hD₂.trans (le_max_right _ _)
    · rw [max_eq_left h]; exact hD₁.trans (le_max_left _ _)
  exact hscale.trans ((mul_le_mul_of_nonneg_left hbig.le hc.le).trans hmd)
end
end Falconer
