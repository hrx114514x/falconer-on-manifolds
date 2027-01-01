import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic

/-! Initial diffuse loss and summable later loss combine for both
orientations. The input limits are the two uniform diffuse estimates and
two enlarged transverse-batch bounds, not new geometric assertions. -/
open Filter
open scoped Topology

namespace Falconer
noncomputable section

theorem plate_late_geometric_budget_tendsto_zero {q C : ℝ} (hq : 0 ≤ q)
    (hq1 : q < 1) (hC : 0 ≤ C) (J : ℕ → ℕ)
    (hJ : ∀ n, n ≤ J n) :
    Tendsto (fun n : ℕ => C*q^(J n)/(1-q)) atTop (𝓝 0) := by
  have hp := (tendsto_const_nhds (x:=C/(1-q))).mul
    (tendsto_pow_atTop_nhds_zero_of_lt_one hq hq1)
  simp only [mul_zero] at hp
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hp
  · exact Eventually.of_forall (fun _ => div_nonneg (mul_nonneg hC (pow_nonneg hq _)) (sub_nonneg.mpr hq1.le))
  · exact Eventually.of_forall (fun n => by
      have h := pow_le_pow_of_le_one hq hq1.le (hJ n)
      calc
        _ ≤ C*q^n/(1-q) := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h hC) (sub_nonneg.mpr hq1.le)
        _ = _ := by ring)

theorem plate_initial_sqrt_loss_tendsto_zero
    (M e : ℕ → ℝ) (hM : Tendsto M atTop (𝓝 0))
    (he : Tendsto e atTop (𝓝 0)) :
    Tendsto (fun n => M n + Real.sqrt (e n)) atTop (𝓝 0) := by
  have hs : Tendsto (fun n => Real.sqrt (e n)) atTop (𝓝 0) := by
    simpa using (Real.continuous_sqrt.continuousAt.tendsto.comp he)
  simpa using hM.add hs

/-- Choosing a single first depth makes the total loss in both
orientations strictly less than half. This version allows the two
directions to have entirely different diffuse smallness rates. -/
theorem plate_choose_initial_depth
    (M₁ M₂ e₁ e₂ : ℕ → ℝ)
    (hM₁ : Tendsto M₁ atTop (𝓝 0)) (hM₂ : Tendsto M₂ atTop (𝓝 0))
    (he₁ : Tendsto e₁ atTop (𝓝 0)) (he₂ : Tendsto e₂ atTop (𝓝 0))
    {q C₁ C₂ : ℝ} (hq : 0 ≤ q) (hq1 : q < 1)
    (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) (J : ℕ → ℕ) (hJ : ∀ n, n ≤ J n)
    (n₀ : ℕ) :
    ∃ n ≥ n₀, M₁ n + Real.sqrt (e₁ n) + M₂ n + Real.sqrt (e₂ n) +
      C₁*q^(J n)/(1-q) + C₂*q^(J n)/(1-q) < (1/2:ℝ) := by
  have h1 := plate_initial_sqrt_loss_tendsto_zero M₁ e₁ hM₁ he₁
  have h2 := plate_initial_sqrt_loss_tendsto_zero M₂ e₂ hM₂ he₂
  have h3 := plate_late_geometric_budget_tendsto_zero hq hq1 hC₁ J hJ
  have h4 := plate_late_geometric_budget_tendsto_zero hq hq1 hC₂ J hJ
  have ht := ((h1.add h2).add h3).add h4
  simp only [add_zero] at ht
  have h' := ht.eventually (gt_mem_nhds (show (0:ℝ) < 1/2 by norm_num))
  obtain ⟨n,hn,hsmall⟩ := ((eventually_ge_atTop n₀).and h').exists
  exact ⟨n,hn,by linarith⟩

/-- The chosen depth leaves strictly more than half of a probability
measure whenever its total removed mass is bounded by the above budget.
The original measure, not renormalized stages, appears in the premise. -/
theorem plate_choose_initial_positive_retained
    (M₁ M₂ e₁ e₂ retained : ℕ → ℝ)
    (hM₁ : Tendsto M₁ atTop (𝓝 0)) (hM₂ : Tendsto M₂ atTop (𝓝 0))
    (he₁ : Tendsto e₁ atTop (𝓝 0)) (he₂ : Tendsto e₂ atTop (𝓝 0))
    {q C₁ C₂ : ℝ} (hq : 0 ≤ q) (hq1 : q < 1)
    (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) (J : ℕ → ℕ) (hJ : ∀ n, n ≤ J n)
    (hret : ∀ n, 1-retained n ≤ M₁ n + Real.sqrt (e₁ n) + M₂ n + Real.sqrt (e₂ n) +
      C₁*q^(J n)/(1-q) + C₂*q^(J n)/(1-q))
    (n₀ : ℕ) : ∃ n ≥ n₀, (1/2:ℝ) < retained n := by
  obtain ⟨n,hn,hsmall⟩ := plate_choose_initial_depth M₁ M₂ e₁ e₂ hM₁ hM₂ he₁ he₂
    hq hq1 hC₁ hC₂ J hJ n₀
  exact ⟨n,hn,by linarith [hret n]⟩

end
end Falconer
