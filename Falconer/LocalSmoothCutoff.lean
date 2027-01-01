import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Tactic.Linarith

/-! A local smooth phase/critical branch can be extended for a local chain
rule without claiming that the original inverse chart is globally smooth. -/

open Set Filter Metric
open scoped ContDiff Topology

namespace Falconer

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [HasContDiffBump E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Cutting off inside the given open set produces a global smooth extension
at a point, equal to the original on a neighborhood of that point. -/
theorem exists_contDiff_eq_near_of_contDiffOn
    {f : E → F} {U : Set E} (hU : IsOpen U) {p : E} (hp : p ∈ U)
    (hf : ContDiffOn ℝ ∞ f U) :
    ∃ F₀ : E → F, ContDiff ℝ ∞ F₀ ∧ F₀ =ᶠ[𝓝 p] f := by
  obtain ⟨r,hr,hsub⟩ := Metric.isOpen_iff.mp hU p hp
  let χ : ContDiffBump p := ⟨r/4,r/2,by positivity,by linarith⟩
  let F₀ : E → F := fun x => χ x • f x
  refine ⟨F₀, contDiff_iff_contDiffAt.mpr fun x => ?_, ?_⟩
  · by_cases hx : x ∈ U
    · exact χ.contDiffAt.smul ((hf x hx).contDiffAt (hU.mem_nhds hx))
    · have hbound : r / 2 < dist x p := lt_of_lt_of_le (half_lt_self hr)
        (le_of_not_gt fun hx' => hx (hsub hx'))
      have hg : ∀ᶠ z in 𝓝 x, r / 2 < dist z p :=
        (isOpen_lt continuous_const (continuous_id.dist continuous_const)).mem_nhds hbound
      exact (contDiffAt_const (c := (0 : F))).congr_of_eventuallyEq
        (hg.mono fun z hz => by simp [F₀, χ.zero_of_le_dist hz.le])
  · have hu : χ =ᶠ[𝓝 p] fun _ => 1 := χ.eventuallyEq_one
    exact hu.mono fun x hx => by
      change χ x = 1 at hx
      simp [F₀, hx]

end Falconer
