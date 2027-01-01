import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic

set_option maxHeartbeats 1000000
namespace Falconer
open scoped ContDiff

/-- Differentiate a directional derivative along a second fixed direction. -/
theorem hasDerivAt_fderiv_apply_const_dir
    {X V : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f : X → V} {z : X} (hf : ContDiffAt ℝ 2 f z) (u v : X) (a : ℝ) :
    HasDerivAt (fun t : ℝ => fderiv ℝ f (z + (t-a) • u) v)
      (fderiv ℝ (fderiv ℝ f) z u v) a := by
  have hline : HasDerivAt (fun t : ℝ => z + (t-a) • u) u a := by
    simpa using (((hasDerivAt_id a).sub_const a).smul_const u).const_add z
  have hD : HasFDerivAt (fderiv ℝ f) (fderiv ℝ (fderiv ℝ f) z) (z + (a-a) • u) := by
    rw [sub_self, zero_smul, add_zero]
    have hC : ContDiffAt ℝ 1 (fderiv ℝ f) z := hf.fderiv_right (by decide : (1 : WithTop ℕ∞) + 1 ≤ 2)
    exact (hC.differentiableAt (by decide)).hasFDerivAt
  have hc : HasDerivAt (fun t : ℝ => fderiv ℝ f (z + (t-a) • u))
      (fderiv ℝ (fderiv ℝ f) z u) a := hD.comp_hasDerivAt a hline
  have hv : HasDerivAt (fun _ : ℝ => v) 0 a := hasDerivAt_const a v
  simpa only [ContinuousLinearMap.map_zero, add_zero] using hc.clm_apply hv

/-- The two real mixed partial derivatives have the same value. -/
theorem hasDerivAt_mixed_partials_pair
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f : ℝ × ℝ → V} {a b : ℝ} (hf : ContDiffAt ℝ 2 f (a,b)) :
    ∃ m : V,
      HasDerivAt (fun t : ℝ => fderiv ℝ f (t,b) (0,1)) m a ∧
      HasDerivAt (fun t : ℝ => fderiv ℝ f (a,t) (1,0)) m b := by
  have hs := hf.isSymmSndFDerivAt (by simp)
  refine ⟨fderiv ℝ (fderiv ℝ f) (a,b) (1,0) (0,1), ?_, ?_⟩
  · simpa [smul_eq_mul, add_sub_cancel] using hasDerivAt_fderiv_apply_const_dir hf (1,0) (0,1) a
  · rw [hs (1,0) (0,1)]
    simpa [smul_eq_mul, add_sub_cancel] using hasDerivAt_fderiv_apply_const_dir hf (0,1) (1,0) b

end Falconer
