import Falconer.RenWeakCVNormalization

namespace Falconer
noncomputable section
open scoped BigOperators RealInnerProductSpace
variable {d : ℕ}

/-- Direct interface for the discrete near-axis induction: the transformed
direction itself works with no unit renormalization, and all original
physical hits have a single common line parameter. -/
theorem renWeakCV_actual_near_tube {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E]
    (G : E →L[ℝ] (Fin d → ℝ)) (v q a x : E) (i : Fin d)
    {C η δ R : ℝ} (hC : ‖G‖ ≤ C) (hη : 0 ≤ η) (hδ : 0 ≤ δ)
    (hR : 1 ≤ R) (hq : G q = Pi.single i 1)
    (hv : ‖v-q‖ ≤ η) (hsmall : 2*C*η*R ≤ 1)
    (hx : ‖renPerpendicular v (x-a)‖ ≤ δ) :
    (∀ j, j≠i → R*|G v j| ≤ |G v i|) ∧
    ∃ t : ℝ, ∀ j, |G x j-(G a j+t*G v j)| ≤ 2*C*δ := by
  have hC0 : 0 ≤ C := (norm_nonneg _).trans hC
  have hs : 2*C*η ≤ 1 := by
    nlinarith [mul_nonneg (show 0 ≤ R-1 by linarith) (show 0 ≤ 2*C*η by positivity)]
  obtain ⟨hi,hsl⟩ := renWeakCV_axis_near G v q i hC hη hq hv (by linarith)
  have hpos : 0 < G v i := by linarith
  have hsl1 (j : Fin d) (hj : j≠i) : |G v j/G v i| ≤ 1 := (hsl j hj).trans hs
  refine ⟨?_, (G x i-G a i)/(G v i),?_⟩
  · intro j hj
    have H := hsl j hj
    rw [abs_div,abs_of_pos hpos,div_le_iff₀ hpos] at H
    rw [abs_of_pos hpos]
    have H' := mul_le_mul_of_nonneg_left H (show 0 ≤ R by linarith)
    nlinarith [mul_le_mul_of_nonneg_right hsmall hpos.le]
  · intro j
    by_cases hj : j=i
    · subst j
      have he : G x i-(G a i+(G x i-G a i)/G v i*G v i)=0 := by
        field_simp [hpos.ne']
        <;> ring
      rw [he,abs_zero]
      positivity
    · have H := renWeakCV_actual_tube_graph G v a x i hC hδ hi hsl1 hx j hj
      convert H using 2 <;> ring

end
end Falconer
