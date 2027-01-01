import Falconer.PlateActualLateScale
import Falconer.PlateStageStart

/-! Combine the two actual oriented payments on the same delayed
relation, with no union over all grid cells. -/
open Set MeasureTheory Filter
open scoped ENNReal Topology
namespace Falconer
namespace FrostmanCube
noncomputable section

variable {d e : ℕ} {P Q : Type*}
variable (C : FrostmanCube d) (D : FrostmanCube e)
  (μ : Measure (Fin d → ℝ)) (ν : Measure (Fin e → ℝ))
  [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  (band : ℕ → PlateAddr d → P → Set (Fin e → ℝ))
  (revBand : ℕ → PlateAddr e → Q → Set (Fin d → ℝ))
  (τ : ℕ → ℝ) (hτ : ∀ n, 0 < τ n) (start : ℕ)

/-- A common geometric bound on the actual modifications in both
orientations gives an actual summable late tail on the same grids. -/
theorem plateActualLate_twoStage (A B e₁ e₂ : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (h₁ : ∀ᶠ j : ℕ in atTop,
      (μ.prod ν) (plateDelayedFirstLoss C D μ ν band revBand τ hτ start j) ≤
        ENNReal.ofReal (A*(plateScale (j+1))^e₁))
    (h₂ : ∀ᶠ j : ℕ in atTop,
      (μ.prod ν) (plateDelayedReverseLoss C D μ ν band revBand τ hτ start j) ≤
        ENNReal.ofReal (B*(plateScale (j+1))^e₂)) :
    ∀ᶠ j : ℕ in atTop,
      (μ.prod ν) (plateDelayedSet C D μ ν band revBand τ hτ start j \
        plateDelayedSet C D μ ν band revBand τ hτ start (j+1)) ≤
        ENNReal.ofReal ((A+B)*(plateScale (j+1))^(min e₁ e₂)) := by
  filter_upwards [h₁,h₂,eventually_ge_atTop start] with j ha hb hj
  rw [(plateDelayedLoss_split C D μ ν band revBand τ hτ start j hj).2]
  apply (measure_union_le _ _).trans ((add_le_add ha hb).trans ?_)
  have hs := plateScale_pos (j+1)
  have hs1 := plateScale_le_one (j+1)
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  rw [add_mul]
  exact add_le_add
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hs hs1 (min_le_left _ _)) hA)
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hs hs1 (min_le_right _ _)) hB)

/-- The preceding eventual geometric estimate can be used directly
in the already verified mass-preservation theorem. -/
theorem plateActualLate_twoStageTail (A B e₁ e₂ : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (he₁ : 0 < e₁) (he₂ : 0 < e₂)
    (h₁ : ∀ᶠ j : ℕ in atTop,
      (μ.prod ν) (plateDelayedFirstLoss C D μ ν band revBand τ hτ start j) ≤
        ENNReal.ofReal (A*(plateScale (j+1))^e₁))
    (h₂ : ∀ᶠ j : ℕ in atTop,
      (μ.prod ν) (plateDelayedReverseLoss C D μ ν band revBand τ hτ start j) ≤
        ENNReal.ofReal (B*(plateScale (j+1))^e₂)) :
    let q := ENNReal.ofReal ((2:ℝ)^(-min e₁ e₂))
    q < 1 ∧ ∃ J ≥ start, ∀ j ≥ J,
      (μ.prod ν) (plateDelayedSet C D μ ν band revBand τ hτ start j \
        plateDelayedSet C D μ ν band revBand τ hτ start (j+1)) ≤
          ENNReal.ofReal (A+B)*q^j := by
  dsimp
  let qR := (2:ℝ)^(-min e₁ e₂)
  have hq : 0 ≤ qR := by dsimp [qR]; positivity
  have hq1 : qR < 1 := by
    dsimp [qR]
    rw [← Real.rpow_zero (2:ℝ)]
    exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (neg_lt_zero.mpr (lt_min he₁ he₂))
  refine ⟨by rw [← ENNReal.ofReal_one]; exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num : (0:ℝ) < 1)).2 hq1,?_⟩
  obtain ⟨J,hJ⟩ := eventually_atTop.mp
    (plateActualLate_twoStage C D μ ν band revBand τ hτ start A B e₁ e₂ hA hB h₁ h₂)
  refine ⟨max start J,le_max_left _ _,fun j hj => (hJ j ((le_max_right _ _).trans hj)).trans ?_⟩
  have h : (plateScale (j+1))^(min e₁ e₂) = qR^(j+1) := plateScale_rpow_eq _ _
  rw [h,pow_succ,← mul_assoc]
  apply le_trans (ENNReal.ofReal_le_ofReal (mul_le_of_le_one_right (by positivity) hq1.le))
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow hq]

end
end FrostmanCube
end Falconer
