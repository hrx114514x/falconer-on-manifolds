import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Normed.Module.FiniteDimension

open Metric Set
open scoped ContDiff InnerProductSpace

namespace Falconer

variable {E V : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The gnomonic sphere chart determined by an orthogonal unit normal and
a linear isometric embedding of the chart variables. -/
noncomputable def gnomonicChart (e : V) (T : E →ₗᵢ[ℝ] V) (y : E) : V :=
  (Real.sqrt (1 + ‖y‖^2))⁻¹ • (e + T y)

theorem gnomonicChart_contDiff (e : V) (T : E →ₗᵢ[ℝ] V) :
    ContDiff ℝ ∞ (gnomonicChart e T) := by
  have hq : ContDiff ℝ ∞ (fun y : E => 1 + ‖y‖^2) :=
    contDiff_const.add (contDiff_norm_sq ℝ)
  have hs := hq.sqrt (fun y => by positivity)
  exact (hs.inv (fun y => (Real.sqrt_pos.2 (by positivity)).ne')).smul
    (contDiff_const.add T.toContinuousLinearMap.contDiff)

theorem norm_gnomonicChart (e : V) (T : E →ₗᵢ[ℝ] V)
    (he : ‖e‖ = 1) (horth : ∀ y, ⟪e,T y⟫_ℝ = 0) (y : E) :
    ‖gnomonicChart e T y‖ = 1 := by
  have heq : ‖e+T y‖^2 = 1+‖y‖^2 := by
    rw [norm_add_sq_real,he,horth,T.norm_map]
    ring
  have hs : Real.sqrt (1+‖y‖^2) = ‖e+T y‖ := by
    rw [←heq, Real.sqrt_sq (norm_nonneg _)]
  rw [gnomonicChart,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity),←hs,
    inv_mul_cancel₀ (Real.sqrt_pos.2 (by positivity)).ne']

/-- On a fixed compact chart box the jet budget is unchanged by rotation. -/
theorem gnomonicChart_rotated_jet_bound [FiniteDimensional ℝ E] (e : V) (T : E →ₗᵢ[ℝ] V)
    (R : ℝ) (n : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ (Q : V →ₗᵢ[ℝ] V) (y : E), ‖y‖ ≤ R →
      ‖iteratedFDeriv ℝ n (Q ∘ gnomonicChart e T) y‖ ≤ C := by
  let g : E → ℝ := fun y => ‖iteratedFDeriv ℝ n (gnomonicChart e T) y‖
  have hn : (n : WithTop ℕ∞) ≤ ∞ := WithTop.coe_le_coe.mpr le_top
  have hc : Continuous g := ((gnomonicChart_contDiff e T).continuous_iteratedFDeriv hn).norm
  obtain ⟨M,hM⟩ := (isCompact_closedBall (0 : E) R).bddAbove_image hc.continuousOn
  refine ⟨max M 0, le_max_right _ _, fun Q y hy => ?_⟩
  rw [Q.norm_iteratedFDeriv_comp_left (gnomonicChart_contDiff e T).contDiffAt hn]
  exact (hM (mem_image_of_mem g (by simpa using hy))).trans (le_max_left _ _)

end Falconer
