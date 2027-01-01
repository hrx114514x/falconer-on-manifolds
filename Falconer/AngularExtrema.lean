import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.Linarith

open Filter Topology

namespace Falconer

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- An odd angular gap, locally constant on positive radial rays near the unit sphere,
attains both signs of its prescribed absolute critical value. -/
theorem exists_angular_signed_extrema
    (f : E → ℝ) (D : ℝ) (w₀ : E) (hw₀ : ‖w₀‖ = 1)
    (hcont : ContinuousOn f {w | ‖w‖ = 1})
    (hodd : ∀ w : E, ‖w‖ = 1 → f (-w) = -f w)
    (hrad : ∀ w : E, ‖w‖ = 1 →
      ∀ᶠ q in nhds w, f q = f ((‖q‖⁻¹ : ℝ) • q))
    (df : E → E →L[ℝ] ℝ)
    (hdiff : ∀ w, ‖w‖ = 1 → HasFDerivAt f (df w) w)
    (hcrit : ∀ w, ‖w‖ = 1 → df w = 0 → |f w| = D) :
    ∃ w : E, ‖w‖ = 1 ∧ f w = D ∧ f (-w) = -D ∧
      ∀ q : E, ‖q‖ = 1 → -D ≤ f q ∧ f q ≤ D := by
  let S : Set E := {w | ‖w‖ = 1}
  have hS : S = Metric.sphere 0 1 := by
    ext w
    simp [S, Metric.mem_sphere, dist_zero_right]
  have hc : IsCompact S := by rw [hS]; exact isCompact_sphere _ _
  obtain ⟨w, hw, hmax⟩ := hc.exists_isMaxOn ⟨w₀, hw₀⟩ hcont
  have hw' : ‖w‖ = 1 := hw
  have hnz : ∀ᶠ q in nhds w, q ≠ 0 :=
    IsOpen.mem_nhds isOpen_compl_singleton (by
      simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
      intro h
      simp [h] at hw')
  have hloc : IsLocalMax f w := by
    change ∀ᶠ q in nhds w, f q ≤ f w
    filter_upwards [hrad w hw', hnz] with q hq hq₀
    have hunit : (‖q‖⁻¹ : ℝ) • q ∈ S := by
      change ‖(‖q‖⁻¹ : ℝ) • q‖ = 1
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hq₀)]
    rw [hq]
    exact (isMaxOn_iff.mp hmax) _ hunit
  have hd : |f w| = D := hcrit w hw' (hloc.hasFDerivAt_eq_zero (hdiff w hw'))
  have hfw : 0 ≤ f w := by
    have hh : f (-w) ≤ f w := (isMaxOn_iff.mp hmax) _ (by change ‖-w‖ = 1; simpa only [norm_neg] using hw')
    rw [hodd w hw'] at hh
    linarith
  rw [abs_of_nonneg hfw] at hd
  refine ⟨w, hw', hd, (hodd w hw').trans (congrArg Neg.neg hd), ?_⟩
  intro q hq
  have hu : f q ≤ f w := (isMaxOn_iff.mp hmax) _ hq
  have hl : f (-q) ≤ f w := (isMaxOn_iff.mp hmax) _ (by change ‖-q‖ = 1; simpa only [norm_neg] using hq)
  rw [hodd q hq, hd] at hl
  exact ⟨by linarith, by simpa only [hd] using hu⟩


end Falconer
