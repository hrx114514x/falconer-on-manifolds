import Falconer.PlateActualLateExplicit

/-! Start-uniform geometric tail for the original delayed relation.
Exactly the cutoff used by the initial-batch loss theorem is retained. -/
open Set MeasureTheory
open scoped ENNReal
namespace Falconer
namespace FrostmanCube
noncomputable section

variable {d e : ℕ} {P Q : Type*}
variable (C : FrostmanCube d) (D : FrostmanCube e)
  (μ : Measure (Fin d → ℝ)) (ν : Measure (Fin e → ℝ))
  [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  (band : ℕ → PlateAddr d → P → Set (Fin e → ℝ))
  (revBand : ℕ → PlateAddr e → Q → Set (Fin d → ℝ))
  (τ : ℕ → ℝ) (hτ : ∀ n, 0 < τ n)

/-- Combine both exact oriented stage estimates without moving the
initial epoch and without requiring the stage-specific threshold to
depend on the chosen initial depth. The constant K and the geometric
rate are independent of start. -/
theorem plateActualLate_uniform_join (α B₁ B₂ L₁ L₂ A₁ A₂ e₁ e₂ : ℝ)
    (hα : 0 < α) (hα1 : α < 1)
    (hB₁ : 1 ≤ B₁) (hB₂ : 1 ≤ B₂)
    (hL₁ : 0 ≤ L₁) (hL₂ : 0 ≤ L₂)
    (hA₁ : 0 ≤ A₁) (hA₂ : 0 ≤ A₂)
    (he₁ : 0 < e₁) (he₂ : 0 < e₂)
    (h₁ : ∀ start j : ℕ, 1 ≤ start → plateInitialEnd α start ≤ j →
      B₁*plateScale (j+1) ≤ 1 →
      L₁*plateScale (j+1)+(B₁*plateScale (j+1))^α ≤
        plateScale (plateReverseDepth α (j+1)) →
      (μ.prod ν) (plateDelayedFirstLoss C D μ ν band revBand τ hτ start j) ≤
        ENNReal.ofReal (A₁*(plateScale (j+1))^e₁))
    (h₂ : ∀ start j : ℕ, 1 ≤ start → plateInitialEnd α start ≤ j →
      B₂*plateScale (j+1) ≤ 1 →
      L₂*plateScale (j+1)+(B₂*plateScale (j+1))^α ≤
        plateScale (plateReverseDepth α (j+1)) →
      (μ.prod ν) (plateDelayedReverseLoss C D μ ν band revBand τ hτ start j) ≤
        ENNReal.ofReal (A₂*(plateScale (j+1))^e₂)) :
    ∃ N : ℕ, 1 ≤ N ∧
      let q := ENNReal.ofReal ((2:ℝ)^(-min e₁ e₂))
      q < 1 ∧ ∀ start ≥ N, ∀ j ≥ plateInitialEnd α start,
        (μ.prod ν) (plateDelayedSet C D μ ν band revBand τ hτ start j \
          plateDelayedSet C D μ ν band revBand τ hτ start (j+1)) ≤
          ENNReal.ofReal (A₁+A₂)*q^j := by
  obtain ⟨N₁,hN₁⟩ := plateActualLate_fixed_threshold hB₁ hL₁ hα hα1.le
  obtain ⟨N₂,hN₂⟩ := plateActualLate_fixed_threshold hB₂ hL₂ hα hα1.le
  let N := max 1 (max N₁ N₂)
  refine ⟨N,le_max_left _ _,?_⟩
  dsimp
  let qR := (2:ℝ)^(-min e₁ e₂)
  have hq : 0 ≤ qR := by dsimp [qR]; positivity
  have hq1 : qR < 1 := by
    dsimp [qR]
    rw [← Real.rpow_zero (2:ℝ)]
    exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (neg_lt_zero.mpr (lt_min he₁ he₂))
  refine ⟨by rw [← ENNReal.ofReal_one]; exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num : (0:ℝ) < 1)).2 hq1,?_⟩
  intro start hstart j hj
  have hstart1 : 1 ≤ start := (le_max_left _ _ : 1 ≤ N).trans hstart
  have hstartJ : start ≤ plateInitialEnd α start := by
    have he := Nat.le_ceil (4*(start:ℝ)/α)
    have hh : (start:ℝ) ≤ 4*(start:ℝ)/α := by
      apply (le_div_iff₀ hα).mpr
      nlinarith [Nat.cast_nonneg (α:=ℝ) start]
    exact_mod_cast (show (start:ℝ) ≤ (plateInitialEnd α start:ℝ) from hh.trans he)
  have h1j : N₁ ≤ j :=
    (le_max_left N₁ N₂).trans ((le_max_right 1 (max N₁ N₂)).trans (hstart.trans (hstartJ.trans hj)))
  have h2j : N₂ ≤ j :=
    (le_max_right N₁ N₂).trans ((le_max_right 1 (max N₁ N₂)).trans (hstart.trans (hstartJ.trans hj)))
  have ha := h₁ start j hstart1 hj (hN₁ j h1j).1 (hN₁ j h1j).2
  have hb := h₂ start j hstart1 hj (hN₂ j h2j).1 (hN₂ j h2j).2
  rw [(plateDelayedLoss_split C D μ ν band revBand τ hτ start j (hstartJ.trans hj)).2]
  apply (measure_union_le _ _).trans ((add_le_add ha hb).trans ?_)
  have hs := plateScale_pos (j+1)
  have hs1 := plateScale_le_one (j+1)
  have hc : ENNReal.ofReal (A₁*(plateScale (j+1))^e₁) +
      ENNReal.ofReal (A₂*(plateScale (j+1))^e₂) ≤
      ENNReal.ofReal ((A₁+A₂)*(plateScale (j+1))^(min e₁ e₂)) := by
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    rw [add_mul]
    exact add_le_add
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hs hs1 (min_le_left _ _)) hA₁)
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hs hs1 (min_le_right _ _)) hA₂)
  apply hc.trans
  have h : (plateScale (j+1))^(min e₁ e₂) = qR^(j+1) := plateScale_rpow_eq _ _
  rw [h,pow_succ,← mul_assoc]
  apply le_trans (ENNReal.ofReal_le_ofReal (mul_le_of_le_one_right (by positivity) hq1.le))
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow hq]

end
end FrostmanCube
end Falconer
