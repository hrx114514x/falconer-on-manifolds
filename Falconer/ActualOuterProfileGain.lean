import Falconer.ActualOuterProfileSelection

namespace Falconer
noncomputable section
/-- Actual two-class outer profile recombination at the single
canonically admissible cutoff. Both original endpoint A_c
contributions cancel exactly, leaving the strict β gain. -/
theorem actual_outer_profile_gain
    (A₁ A₂ : ℕ→ℝ) (l β e : ℝ) (h : ℕ) {c N : ℕ} (hcN : c≤N) (hl : 0≤l)
    (hpost : ∀ j, c≤j → j≤N → β-e≤A₁ j ∧ β-e≤A₂ j)
    (hcost : min (profileIntervalCost A₁ c 0 c) (profileIntervalCost A₂ c 0 c)≤β+e)
    {R l₀ l₁ l₂ : ℝ} (hR : 1≤R) :
    R^(-A₁ c-A₂ c+min (profileIntervalCost A₁ c 0 c) (profileIntervalCost A₂ c 0 c)+l₀)*
      Real.sqrt (R^(2*A₁ c-intervalPotential A₁ l h c N+l₁)*
        R^(2*A₂ c-intervalPotential A₂ l h c N+l₂)) ≤
      R^(-β+3*e+l₀+(l₁+l₂)/2) := by
  obtain ⟨hV₁,hV₂⟩ := actual_outer_profile_potentials A₁ A₂ l β e h hcN hl hpost
  rw [outer_profile_recombination (by linarith : 0<R)]
  exact Real.rpow_le_rpow_of_exponent_le hR (by linarith)

/-- The polynomial rectangle charge is paid within the same positive
outer gain. Constants and the finite-dimensional losses are explicit. -/
theorem actual_outer_profile_rectangle_gain
    {R β e loss ξ : ℝ} (hR : 1≤R) (hβ : 0<β)
    (hsmall : 3*e+loss≤β/4) (hξ : 2*ξ≤β/4) :
    R^(2*ξ)*R^(-β+3*e+loss)≤R^(-β/2) := by
  rw [← Real.rpow_add (by linarith : 0<R)]
  exact Real.rpow_le_rpow_of_exponent_le hR (by linarith)
end
end Falconer
