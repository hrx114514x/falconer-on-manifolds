import Falconer.GraphBound
import Mathlib.Analysis.Complex.Basic

namespace Falconer
open scoped BigOperators

/-- A retained edge coefficient of modulus at most one does not increase the
row/column Schur bound. The phase or multiplier need not factor by vertex. -/
theorem two_mul_norm_sum_edge_pairing_le {ι κ : Type*}
    (s : Finset ι) (t : Finset κ) (Adj : ι → κ → Prop) [DecidableRel Adj]
    (u : ι → ℂ) (v : κ → ℂ) (z : ι → κ → ℂ) (R C : ℕ)
    (hz : ∀ i ∈ s, ∀ j ∈ t.filter (Adj i), ‖z i j‖ ≤ 1)
    (hR : ∀ i ∈ s, (t.filter (Adj i)).card ≤ R)
    (hC : ∀ j ∈ t, (s.filter (fun i => Adj i j)).card ≤ C) :
    2 * ‖∑ i ∈ s, ∑ j ∈ t.filter (Adj i), z i j * (u i * v j)‖ ≤
      (R : ℝ) * (∑ i ∈ s, ‖u i‖ ^ 2) + (C : ℝ) * (∑ j ∈ t, ‖v j‖ ^ 2) := by
  have bound :
      ‖∑ i ∈ s, ∑ j ∈ t.filter (Adj i), z i j * (u i * v j)‖ ≤
        ∑ i ∈ s, ∑ j ∈ t.filter (Adj i), |‖u i‖| * |‖v j‖| := by
    calc
      _ ≤ ∑ i ∈ s, ‖∑ j ∈ t.filter (Adj i), z i j * (u i * v j)‖ :=
        norm_sum_le _ _
      _ ≤ _ := by
        refine Finset.sum_le_sum fun i hi => (norm_sum_le _ _).trans ?_
        refine Finset.sum_le_sum fun j hj => ?_
        simp only [norm_mul, abs_of_nonneg (norm_nonneg _)]
        calc
          ‖z i j‖ * (‖u i‖ * ‖v j‖) ≤ 1 * (‖u i‖ * ‖v j‖) :=
            mul_le_mul_of_nonneg_right (hz i hi j hj) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
          _ = _ := one_mul _
  exact (mul_le_mul_of_nonneg_left bound (by norm_num)).trans
    (two_mul_sum_incident_abs_products_le s t Adj (fun i => ‖u i‖) (fun j => ‖v j‖) R C hR hC)

end Falconer
