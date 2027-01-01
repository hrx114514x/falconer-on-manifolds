import Mathlib.Analysis.InnerProductSpace.Projection
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Tactic

/-! Radial plate tangent estimate. The geodesic endpoint reversal identity
for Dlog and the transverse singular-value bound are explicit geometric
premises. A quantitative bound in the true orthogonal complement of the
kernel then controls reverse directions, including pin shifts. -/

open Set
open scoped InnerProductSpace
namespace Falconer

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Orthogonal projection to the actual kernel removes exactly the part
annihilated by the derivative. -/
theorem plateRadialNormal_kernel_residual (D : E →L[ℝ] F)
    [(LinearMap.ker D.toLinearMap).HasOrthogonalProjection] (v : E) :
    v - ((LinearMap.ker D.toLinearMap).orthogonalProjection v : E) ∈ (LinearMap.ker D.toLinearMap)ᗮ ∧
      D (v - ((LinearMap.ker D.toLinearMap).orthogonalProjection v : E)) = D v := by
  refine ⟨(LinearMap.ker D.toLinearMap).sub_orthogonalProjection_mem_orthogonal v, ?_⟩
  have hz : D ((LinearMap.ker D.toLinearMap).orthogonalProjection v : E) = 0 :=
    ((LinearMap.ker D.toLinearMap).orthogonalProjection v).property
  simp [hz]

/-- The true nearest kernel point gives a bound on the distance to the
kernel under a transverse lower singular-value estimate. -/
theorem plateRadialNormal_kernel_distance (D : E →L[ℝ] F)
    [(LinearMap.ker D.toLinearMap).HasOrthogonalProjection] {σ : ℝ} (hσ : 0 < σ)
    (htrans : ∀ u ∈ (LinearMap.ker D.toLinearMap)ᗮ, σ * ‖u‖ ≤ ‖D u‖) (v : E) :
    Metric.infDist v ((LinearMap.ker D.toLinearMap) : Set E) ≤ ‖D v‖ / σ := by
  obtain ⟨hm, he⟩ := plateRadialNormal_kernel_residual D v
  have hb := htrans _ hm
  rw [he] at hb
  refine (Metric.infDist_le_dist_of_mem ((LinearMap.ker D.toLinearMap).orthogonalProjection v).property).trans ?_
  rw [dist_eq_norm]
  exact (le_div_iff₀ hσ).mpr (by linarith)

/-- Apply the preceding estimate to a pin shifted within its grid cell:
one uses the same original representative's kernel, not a new plane. -/
theorem plateRadialNormal_shifted_kernel_distance (D : E →L[ℝ] F)
    [(LinearMap.ker D.toLinearMap).HasOrthogonalProjection] {σ : ℝ} (hσ : 0 < σ)
    (htrans : ∀ u ∈ (LinearMap.ker D.toLinearMap)ᗮ, σ * ‖u‖ ≤ ‖D u‖)
    (v w : E) {b : ℝ} (hshift : ‖w-v‖ ≤ b) :
    Metric.infDist w ((LinearMap.ker D.toLinearMap) : Set E) ≤ b + ‖D v‖ / σ := by
  obtain ⟨hm, he⟩ := plateRadialNormal_kernel_residual D v
  have hb := htrans _ hm
  rw [he] at hb
  have hres : ‖v - ((LinearMap.ker D.toLinearMap).orthogonalProjection v : E)‖ ≤ ‖D v‖ / σ :=
    (le_div_iff₀ hσ).mpr (by linarith)
  apply (Metric.infDist_le_dist_of_mem ((LinearMap.ker D.toLinearMap).orthogonalProjection v).property).trans
  rw [dist_eq_norm, show w - ((LinearMap.ker D.toLinearMap).orthogonalProjection v : E) =
    (w-v) + (v - ((LinearMap.ker D.toLinearMap).orthogonalProjection v : E)) by abel]
  exact (norm_add_le _ _).trans (add_le_add hshift hres)

section
variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    (H : Submodule ℝ W) [Hᗮ.HasOrthogonalProjection]

/-- The defining map L is precisely normal projection after logarithm. -/
noncomputable def plateRadialNormal_log (z : W) : Hᗮ := Hᗮ.orthogonalProjection z

/-- The radial derivative identity passes through the normal projection
with its exact signed factor. -/
theorem plateRadialNormal_derivative_identity
    (Dlog : E →L[ℝ] W) (v : E) (z : W) (ρ : ℝ)
    (hrad : Dlog v = (-ρ⁻¹) • z) :
    (Hᗮ.orthogonalProjection.comp Dlog) v =
      (-ρ⁻¹) • plateRadialNormal_log H z := by
  simp [ContinuousLinearMap.comp_apply, hrad, plateRadialNormal_log]

/-- At a band point the derivative of the plate defining map on the
backward unit direction is bounded by the band error divided by the
separation distance. -/
theorem plateRadialNormal_derivative_bound
    (Dlog : E →L[ℝ] W) (v : E) (z : W) {ρ ρ₀ C r : ℝ}
    (hρ₀ : 0 < ρ₀) (hρ : ρ₀ ≤ ρ)
    (hrad : Dlog v = (-ρ⁻¹) • z)
    (hband : ‖plateRadialNormal_log H z‖ ≤ C*r) :
    ‖(Hᗮ.orthogonalProjection.comp Dlog) v‖ ≤ C*r/ρ₀ := by
  rw [plateRadialNormal_derivative_identity H Dlog v z ρ hrad,
      norm_smul, Real.norm_eq_abs, abs_neg, abs_of_nonneg (inv_nonneg.mpr (hρ₀.le.trans hρ))]
  calc
    _ ≤ ρ⁻¹ * (C*r) := mul_le_mul_of_nonneg_left hband (inv_nonneg.mpr (hρ₀.le.trans hρ))
    _ = C*r/ρ := by ring
    _ ≤ C*r/ρ₀ := div_le_div_of_nonneg_left ((norm_nonneg _).trans hband) hρ₀ hρ

/-- Formula (1) of the plate argument, with the pin representative
error. The actual kernel of normal-projected Dlog is used; the inverse
singular value and normal-chart geodesic derivative remain assumptions. -/
theorem plateRadialNormal_actual_estimate
    (Dlog : E →L[ℝ] W) (v w : E) (z : W) {ρ ρ₀ C r σ A : ℝ}
    [ (LinearMap.ker (Hᗮ.orthogonalProjection.comp Dlog).toLinearMap).HasOrthogonalProjection ]
    (hρ₀ : 0 < ρ₀) (hρ : ρ₀ ≤ ρ) (hσ : 0 < σ)
    (hrad : Dlog v = (-ρ⁻¹) • z)
    (hband : ‖plateRadialNormal_log H z‖ ≤ C*r)
    (htrans : ∀ u ∈ (LinearMap.ker (Hᗮ.orthogonalProjection.comp Dlog).toLinearMap)ᗮ,
      σ * ‖u‖ ≤ ‖(Hᗮ.orthogonalProjection.comp Dlog) u‖)
    (hshift : ‖w-v‖ ≤ A*r) :
    Metric.infDist w ((LinearMap.ker (Hᗮ.orthogonalProjection.comp Dlog).toLinearMap) : Set E) ≤
      (A + C/(ρ₀*σ))*r := by
  have h := plateRadialNormal_shifted_kernel_distance
    (Hᗮ.orthogonalProjection.comp Dlog) hσ htrans v w hshift
  have hd := plateRadialNormal_derivative_bound H Dlog v z hρ₀ hρ hrad hband
  calc
    _ ≤ A*r + (C*r/ρ₀)/σ := h.trans (add_le_add_left (div_le_div_of_nonneg_right hd hσ.le) _)
    _ = _ := by ring

/-- On separated support, the logarithm and its unit radial direction give
comparable bands via the exact normal projection norm identity. -/
theorem plateRadialNormal_log_direction_norm (v z : W) {ρ : ℝ}
    (hρ : 0 ≤ ρ) (hz : z = ρ • v) :
    ‖plateRadialNormal_log H z‖ = ρ * ‖plateRadialNormal_log H v‖ := by
  rw [hz, plateRadialNormal_log, map_smul, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg hρ, ← plateRadialNormal_log]

theorem plateRadialNormal_log_band_comparison (v z : W) {ρ ρ₀ ρ₁ : ℝ}
    (hρ₀ : 0 ≤ ρ₀) (hlo : ρ₀ ≤ ρ) (hhi : ρ ≤ ρ₁) (hz : z = ρ • v) :
    ρ₀ * ‖plateRadialNormal_log H v‖ ≤ ‖plateRadialNormal_log H z‖ ∧
    ‖plateRadialNormal_log H z‖ ≤ ρ₁ * ‖plateRadialNormal_log H v‖ := by
  rw [plateRadialNormal_log_direction_norm H v z (hρ₀.trans hlo) hz]
  exact ⟨mul_le_mul_of_nonneg_right hlo (norm_nonneg _),
    mul_le_mul_of_nonneg_right hhi (norm_nonneg _)⟩

/-- Enlarge a plate's defining-map band to absorb moving a pin or a
second-coordinate point within one cell, using a single fixed reference
plate. -/
theorem plateRadialNormal_enlarge_band (L L₀ : F) {C A r : ℝ}
    (hband : ‖L‖ ≤ C*r) (hshift : ‖L₀-L‖ ≤ A*r) :
    ‖L₀‖ ≤ (C+A)*r := by
  calc
    ‖L₀‖ = ‖L + (L₀-L)‖ := by congr 1 <;> abel
    _ ≤ ‖L‖ + ‖L₀-L‖ := norm_add_le _ _
    _ ≤ C*r+A*r := add_le_add hband hshift
    _ = _ := by ring

end
end Falconer
