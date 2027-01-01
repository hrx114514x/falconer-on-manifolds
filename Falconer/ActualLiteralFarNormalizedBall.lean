import Falconer.ActualLiteralDirectConversion
open Set Metric
namespace Falconer
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [FiniteDimensional ℝ E] [HasContDiffBump E] [MeasurableSpace E] [BorelSpace E]

/-- The fixed positive physical zoom sends the actual small root
ball to the exact normalized stationary collar. Thus restriction of
the far coefficient family introduces no extra support assumption. -/
theorem actualLiteralFar_normalized_ball_iff
    (e r : ℝ) (he : 0<e) (x:E) :
    literalPhysicalNormalize e he.ne' x∈closedBall (0:E) r ↔ x∈closedBall (0:E) (e*r) := by
  rw [mem_closedBall,dist_zero_right,mem_closedBall,dist_zero_right]
  have hEq := literalPhysicalNormalize_exact e he.ne' x
  have hnorm : ‖x‖=e*‖literalPhysicalNormalize e he.ne' x‖ := by
    calc
      ‖x‖ = ‖e • literalPhysicalNormalize e he.ne' x‖ := congrArg norm hEq.symm
      _ = _ := by rw [norm_smul,Real.norm_eq_abs,abs_of_pos he]
  rw [hnorm]
  exact (mul_le_mul_left he).symm

theorem actualLiteralFar_fit_physical_ball
    (e R : ℝ) (he:0<e) (hR:0≤R) (hsmall:R≤e/80) :
    ∃ r:ℝ,0≤r∧r≤1/80∧e*r=R∧
      ∀ x:E,x∈closedBall (0:E) R→literalPhysicalNormalize e he.ne' x∈closedBall (0:E) r := by
  refine ⟨R/e,div_nonneg hR he.le,?_,?_,?_⟩
  · apply (div_le_iff₀ he).mpr
    linarith only [hsmall]
  · field_simp [he.ne']
  · intro x hx
    apply (actualLiteralFar_normalized_ball_iff e (R/e) he x).2
    rw [show e*(R/e)=R by field_simp [he.ne']]
    exact hx
end
end Falconer
