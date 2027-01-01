import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Tactic.Linarith

/-! Fixed product cutoffs equal one on the covering half-balls and
have topological support strictly inside the derivative neighborhoods. -/

open Set Metric
open scoped ContDiff

namespace Falconer

variable {P V : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [HasContDiffBump P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [HasContDiffBump V]

theorem exists_offCap_product_bump (p : P) (v : V) {r : ℝ} (hr : 0 < r) :
    ∃ χ : P × V → ℝ, ContDiff ℝ ∞ χ ∧ (∀ z, χ z ∈ Icc 0 1) ∧
      (∀ z ∈ closedBall p (r / 2) ×ˢ closedBall v (r / 2), χ z = 1) ∧
      tsupport χ ⊆ ball p r ×ˢ ball v r := by
  let fp : ContDiffBump p := ⟨r/2, 3*r/4, by linarith, by linarith⟩
  let fv : ContDiffBump v := ⟨r/2, 3*r/4, by linarith, by linarith⟩
  let χ (z : P × V) : ℝ := fp z.1 * fv z.2
  refine ⟨χ, (fp.contDiff.comp contDiff_fst).mul (fv.contDiff.comp contDiff_snd),
    fun z => ⟨mul_nonneg fp.nonneg fv.nonneg, mul_le_one₀ fp.le_one fv.nonneg fv.le_one⟩,
    ?_, ?_⟩
  · intro z hz
    simp [χ, fp.one_of_mem_closedBall hz.1, fv.one_of_mem_closedBall hz.2]
  · have hset : Function.support χ ⊆ closedBall p (3*r/4) ×ˢ closedBall v (3*r/4) := by
      intro z hz
      have hfp : fp z.1 ≠ 0 := fun h => hz (by simp [χ, h])
      have hfv : fv z.2 ≠ 0 := fun h => hz (by simp [χ, h])
      have hp' : z.1 ∈ Function.support fp := hfp
      have hv' : z.2 ∈ Function.support fv := hfv
      rw [fp.support_eq] at hp'
      rw [fv.support_eq] at hv'
      exact ⟨ball_subset_closedBall hp', ball_subset_closedBall hv'⟩
    have hc := closure_minimal hset (isClosed_closedBall.prod isClosed_closedBall)
    intro z hz
    have hzz := hc hz
    exact ⟨mem_ball.mpr ((mem_closedBall.mp hzz.1).trans_lt (by linarith)),
      mem_ball.mpr ((mem_closedBall.mp hzz.2).trans_lt (by linarith))⟩

end Falconer
