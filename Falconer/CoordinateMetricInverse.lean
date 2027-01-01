import Falconer.CoordinateKoszul
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! A smooth positive coordinate metric in finite dimensions supplies its
own smooth inverse metric and Christoffel field. -/
open scoped InnerProductSpace ContDiff
namespace Falconer

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem positive_metric_injective (G : E →L[ℝ] E)
    (hp : ∀ v ≠ 0, 0 < ⟪G v,v⟫_ℝ) : Function.Injective G := by
  intro x y h
  by_contra hxy
  have hg : G (x-y) = 0 := by rw [map_sub, h, sub_self]
  simpa [hg] using hp (x-y) (sub_ne_zero.mpr hxy)

section Finite
variable [FiniteDimensional ℝ E] [CompleteSpace E]

/-- The operator of a positive definite metric is a continuous linear
equivalence, so operator inversion applies without choosing a basis. -/
noncomputable def positiveMetricEquiv (G : E →L[ℝ] E)
    (hp : ∀ v ≠ 0, 0 < ⟪G v,v⟫_ℝ) : E ≃L[ℝ] E :=
  ContinuousLinearEquiv.ofBijective G
    (LinearMap.ker_eq_bot.mpr (positive_metric_injective G hp))
    (LinearMap.range_eq_top.mpr (LinearMap.injective_iff_surjective.mp
      (positive_metric_injective G hp)))

theorem positiveMetricEquiv_coe (G : E →L[ℝ] E)
    (hp : ∀ v ≠ 0, 0 < ⟪G v,v⟫_ℝ) :
    ((positiveMetricEquiv G hp) : E →L[ℝ] E) = G :=
  ContinuousLinearEquiv.coe_ofBijective _ _ _

theorem metric_inverse_spec (G : E →L[ℝ] E)
    (hp : ∀ v ≠ 0, 0 < ⟪G v,v⟫_ℝ) (v : E) :
    G (G.inverse v) = v := by
  rw [← positiveMetricEquiv_coe G hp, ContinuousLinearMap.inverse_equiv]
  exact (positiveMetricEquiv G hp).apply_symm_apply v

theorem metric_inverse_left (G : E →L[ℝ] E)
    (hp : ∀ v ≠ 0, 0 < ⟪G v,v⟫_ℝ) (v : E) :
    G.inverse (G v) = v :=
  positive_metric_injective G hp (metric_inverse_spec G hp (G v))

theorem metric_inverse_pos (G : E →L[ℝ] E)
    (hp : ∀ v ≠ 0, 0 < ⟪G v,v⟫_ℝ) {v : E} (hv : v ≠ 0) :
    0 < ⟪v,G.inverse v⟫_ℝ := by
  have hn : G.inverse v ≠ 0 := by
    intro h
    exact hv ((metric_inverse_spec G hp v).symm.trans (by rw [h,map_zero]))
  simpa only [metric_inverse_spec G hp] using hp (G.inverse v) hn

theorem contDiffOn_coordinateMetric_inverse {U : Set E} {G : E → E →L[ℝ] E}
    (hG : ContDiffOn ℝ ∞ G U) (hp : ∀ x ∈ U, ∀ v ≠ 0, 0 < ⟪G x v,v⟫_ℝ) :
    ContDiffOn ℝ ∞ (fun x ↦ (G x).inverse) U := by
  intro x hx
  have hI : ContDiffAt ℝ ∞ ContinuousLinearMap.inverse (G x) := by
    rw [← positiveMetricEquiv_coe (G x) (hp x hx)]
    exact contDiffAt_map_inverse _
  exact hI.comp_contDiffWithinAt x (hG x hx)

theorem contDiffOn_metric_coordinateChristoffel {U : Set E} {G : E → E →L[ℝ] E}
    (hU : IsOpen U) (hG : ContDiffOn ℝ ∞ G U)
    (hp : ∀ x ∈ U, ∀ v ≠ 0, 0 < ⟪G x v,v⟫_ℝ) :
    ContDiffOn ℝ ∞ (fun x ↦ coordinateChristoffel (G x).inverse (fderiv ℝ G x)) U := by
  exact contDiffOn_coordinateChristoffel (contDiffOn_coordinateMetric_inverse hG hp)
    (hG.fderiv_of_isOpen hU (by simp))

end Finite
end Falconer
