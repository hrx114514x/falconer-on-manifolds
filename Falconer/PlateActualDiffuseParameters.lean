import Falconer.PlateActualLateScale

/-! The strict initial-stage margin is attainable whenever each
original Frostman exponent exceeds k−1. -/
namespace Falconer
noncomputable section
open Filter
open scoped Topology

theorem plateActualDiffuse_choose_parameters {a₀ a₁ D : ℝ}
    (ha₀ : 0 < a₀) (ha₁ : 0 < a₁) (hD : 0 ≤ D) :
    ∃ α b : ℝ, 0 < α ∧ α < 1 ∧ 0 < b ∧
      0 < a₀-2*D*α-8*b/α ∧ 0 < a₁-2*D*α-8*b/α := by
  let a := min a₀ a₁
  have ha : 0 < a := lt_min ha₀ ha₁
  let α := min (1/2:ℝ) (a/(8*(D+1)))
  have hα : 0 < α := lt_min (by norm_num) (by positivity)
  have hα1 : α < 1 := (min_le_left _ _).trans_lt (by norm_num)
  let b := α*a/32
  have hb : 0 < b := by dsimp [b]; positivity
  have hαa : α ≤ a/(8*(D+1)) := min_le_right _ _
  have hbound : 2*D*α ≤ a/4 := by
    have h := (le_div_iff₀ (show 0 < 8*(D+1) by positivity)).mp hαa
    nlinarith [show 0 ≤ α by linarith]
  have hba : 8*b/α = a/4 := by
    dsimp [b]; field_simp [hα.ne']; ring
  refine ⟨α,b,hα,hα1,hb,?_,?_⟩
  · rw [hba]
    linarith [min_le_left a₀ a₁]
  · rw [hba]
    linarith [min_le_right a₀ a₁]

/-- At any positive radius the geometric mesh eventually resolves
that radius; this transfers finite coarse caps to the common limit. -/
theorem plateScale_eventual_below {u : ℝ} (hu : 0 < u) :
    ∀ᶠ N : ℕ in atTop, plateScale N ≤ u := by
  have h := plateScale_eventual_small (C:=u⁻¹) (p:=1) zero_lt_one
  filter_upwards [h] with N hN
  rw [Real.rpow_one] at hN
  calc
    plateScale N = u*(u⁻¹*plateScale N) := by field_simp
    _ ≤ u*1 := mul_le_mul_of_nonneg_left hN hu.le
    _ = u := mul_one _

end
end Falconer
