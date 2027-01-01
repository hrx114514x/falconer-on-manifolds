import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic

open scoped InnerProductSpace ContDiff

namespace Falconer

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The positively oriented metric unit normal to the Euclidean hyperplane
perpendicular to the angular parameter. -/
noncomputable def movingMetricNormal (K : E →L[ℝ] E) (e : E) : E :=
  (Real.sqrt ⟪e, K e⟫_ℝ)⁻¹ • K e

theorem movingMetricNormal_pairing (G K : E →L[ℝ] E) (e v : E)
    (hGK : G (K e) = e) :
    ⟪G (movingMetricNormal K e), v⟫_ℝ =
      (Real.sqrt ⟪e, K e⟫_ℝ)⁻¹ * ⟪e,v⟫_ℝ := by
  rw [movingMetricNormal, map_smul, hGK, real_inner_smul_left]

theorem movingMetricNormal_unit (G K : E →L[ℝ] E) (e : E)
    (hGK : G (K e) = e) (hp : 0 < ⟪e, K e⟫_ℝ) :
    ⟪G (movingMetricNormal K e), movingMetricNormal K e⟫_ℝ = 1 := by
  rw [movingMetricNormal_pairing G K e _ hGK, movingMetricNormal, real_inner_smul_right]
  have ha : Real.sqrt ⟪e, K e⟫_ℝ ≠ 0 := (Real.sqrt_pos.2 hp).ne'
  have hb := Real.sq_sqrt hp.le
  field_simp

theorem movingMetricNormal_orthogonal (G K : E →L[ℝ] E) (e v : E)
    (hGK : G (K e) = e) (hv : ⟪e,v⟫_ℝ = 0) :
    ⟪G (movingMetricNormal K e),v⟫_ℝ = 0 := by
  simp [movingMetricNormal_pairing G K e v hGK, hv]

theorem movingMetricNormal_projection_eq_sqrt (K : E →L[ℝ] E) (e : E)
    (hp : 0 < ⟪e, K e⟫_ℝ) :
    ⟪e, movingMetricNormal K e⟫_ℝ = Real.sqrt ⟪e, K e⟫_ℝ := by
  rw [movingMetricNormal, real_inner_smul_right]
  have ha : Real.sqrt ⟪e, K e⟫_ℝ ≠ 0 := (Real.sqrt_pos.2 hp).ne'
  rw [inv_mul_eq_div, div_eq_iff ha]
  simpa only [pow_two] using (Real.sq_sqrt hp.le).symm

theorem movingMetricNormal_projection_pos (K : E →L[ℝ] E) (e : E)
    (hp : 0 < ⟪e, K e⟫_ℝ) :
    0 < ⟪e, movingMetricNormal K e⟫_ℝ := by
  rw [movingMetricNormal, real_inner_smul_right]
  exact mul_pos (inv_pos.2 (Real.sqrt_pos.2 hp)) hp

@[simp] theorem movingMetricNormal_neg (K : E →L[ℝ] E) (e : E) :
    movingMetricNormal K (-e) = -movingMetricNormal K e := by
  simp [movingMetricNormal]

theorem movingMetricNormal_id (e : E) (he : ‖e‖ = 1) :
    movingMetricNormal (ContinuousLinearMap.id ℝ E) e = e := by
  simp [movingMetricNormal, real_inner_self_eq_norm_sq, he]

theorem contDiffOn_movingMetricNormal
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {s : Set X} {k : WithTop ℕ∞}
    {K : X → E →L[ℝ] E} {e : X → E}
    (hK : ContDiffOn ℝ k K s) (he : ContDiffOn ℝ k e s)
    (hp : ∀ x ∈ s, 0 < ⟪e x, K x (e x)⟫_ℝ) :
    ContDiffOn ℝ k (fun x => movingMetricNormal (K x) (e x)) s := by
  have hv := hK.clm_apply he
  exact (((he.inner ℝ hv).sqrt (fun x hx => (hp x hx).ne')).inv
    (fun x hx => (Real.sqrt_pos.2 (hp x hx)).ne')).smul hv

end Falconer
