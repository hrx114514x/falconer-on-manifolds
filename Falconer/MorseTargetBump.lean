import Falconer.SmoothMorseExtension
import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.Linarith

open Set Metric
open scoped ContDiff Topology

namespace Falconer

variable {P E : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [HasContDiffBump E]
    [FiniteDimensional ℝ E]

/-- A single fixed compact target bump serves all parameters. Pulling it
back through a joint angular chart and multiplying by a compact parameter
cutoff gives a global smooth source cutoff, with support in the inverse
image parametrization of the compact target product. -/
theorem exists_morse_target_pullback_cutoff
    {D : Set (P × E)} (hD : IsOpen D) {K : Set P} (hK : IsCompact K)
    (F : P × E → E) (G : P × E → P × E)
    (hF : ContDiffOn ℝ ∞ F D) (c : P → ℝ) (hc : ContDiff ℝ ∞ c)
    (hc0 : ∀ p ∉ K, c p = 0)
    (β : ContDiffBump (0 : E))
    (hG : ContinuousOn G (K ×ˢ closedBall (0 : E) β.rOut))
    (hGD : MapsTo G (K ×ˢ closedBall (0 : E) β.rOut) D)
    (hleft : ∀ z ∈ D, z.1 ∈ K → F z ∈ closedBall (0 : E) β.rOut →
      G (z.1, F z) = z) :
    ∃ χ : P × E → ℝ, ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧
      tsupport χ ⊆ G '' (K ×ˢ closedBall (0 : E) β.rOut) ∧
      (∀ z ∈ D, χ z = c z.1 * β (F z)) ∧
      (∀ z ∈ D, F z ∈ closedBall (0 : E) β.rIn → χ z = c z.1) := by
  let S := G '' (K ×ˢ closedBall (0 : E) β.rOut)
  have hS : IsCompact S := (hK.prod (isCompact_closedBall _ _)).image_of_continuousOn hG
  have hSD : S ⊆ D := by
    rintro z ⟨y,hy,rfl⟩
    exact hGD hy
  let f : P × E → ℝ := fun z => c z.1 * β (F z)
  have hf : ContDiffOn ℝ ∞ f D :=
    (hc.comp contDiff_fst).contDiffOn.mul (β.contDiff.comp_contDiffOn hF)
  have hf0 : ∀ z ∈ D \ S, f z = 0 := by
    intro z hz
    by_cases hp : z.1 ∈ K
    · have hnot : F z ∉ closedBall (0 : E) β.rOut := fun hv =>
        hz.2 ⟨(z.1,F z), ⟨hp,hv⟩, hleft z hz.1 hp hv⟩
      have hdist : β.rOut ≤ dist (F z) 0 := le_of_lt (lt_of_not_ge hnot)
      simp [f, β.zero_of_le_dist hdist]
    · simp [f, hc0 _ hp]
  obtain ⟨χ,hχ,hχcompact,hχeq,hχ0⟩ :=
    smooth_zero_extension_inside_compact hD hS hSD f hf hf0
  refine ⟨χ,hχ,hχcompact, ?_,hχeq,?_⟩
  · apply closure_minimal _ hS.isClosed
    intro z hz
    by_contra hn
    by_cases hd : z ∈ D
    · exact hz (hχeq z hd |>.trans (hf0 z ⟨hd,hn⟩))
    · exact hz (hχ0 z hd)
  · intro z hz hv
    rw [hχeq z hz]
    change c z.1 * β (F z) = c z.1
    rw [β.one_of_mem_closedBall hv, mul_one]

theorem exists_morse_fixed_target_bump {ε : ℝ} (hε : 0 < ε) :
    ∃ β : ContDiffBump (0 : E), β.rIn = ε ∧ β.rOut = 2 * ε ∧
      ContDiff ℝ ∞ β ∧ HasCompactSupport β ∧
      tsupport β = closedBall (0 : E) (2 * ε) ∧
      (∀ v ∈ closedBall (0 : E) ε, β v = 1) := by
  let β : ContDiffBump (0 : E) := ⟨ε, 2 * ε, hε, by linarith⟩
  refine ⟨β, rfl, rfl, β.contDiff, ?_, β.tsupport_eq, ?_⟩
  · change IsCompact (tsupport β)
    rw [β.tsupport_eq]
    exact isCompact_closedBall _ _
  · intro v hv
    exact β.one_of_mem_closedBall hv

end Falconer
