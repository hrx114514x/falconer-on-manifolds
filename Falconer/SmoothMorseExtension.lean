import Mathlib.Analysis.Calculus.ContDiff.Basic

/-! Compact support strictly inside an inverse coordinate domain permits
a smooth global zero extension of the transformed amplitude. -/

open Set Filter
open scoped ContDiff Topology

namespace Falconer

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem smooth_zero_extension_inside_compact
    {U K : Set E} (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U)
    (f : E → F) (hf : ContDiffOn ℝ ∞ f U) (hf0 : ∀ x ∈ U \ K, f x = 0) :
    ∃ A : E → F, ContDiff ℝ ∞ A ∧ HasCompactSupport A ∧
      (∀ x ∈ U, A x = f x) ∧ (∀ x ∉ U, A x = 0) := by
  classical
  let A := U.indicator f
  have hA0 : ∀ x ∉ K, A x = 0 := by
    intro x hx
    by_cases hu : x ∈ U
    · rw [show A x = f x from indicator_of_mem hu _, hf0 x ⟨hu, hx⟩]
    · exact indicator_of_not_mem hu _
  refine ⟨A, contDiff_iff_contDiffAt.mpr fun x => ?_, ?_,
    fun x hx => indicator_of_mem hx _, fun x hx => indicator_of_not_mem hx _⟩
  · by_cases hx : x ∈ U
    · have hN : ∀ᶠ z in 𝓝 x, z ∈ U := hU.mem_nhds hx
      exact ((hf x hx).contDiffAt hN).congr_of_eventuallyEq
        (hN.mono fun z hz => indicator_of_mem hz _)
    · have hN : ∀ᶠ z in 𝓝 x, z ∈ Kᶜ := hK.isClosed.isOpen_compl.mem_nhds (show x ∈ Kᶜ from fun hk => hx (hKU hk))
      exact (contDiffAt_const (c := (0 : F))).congr_of_eventuallyEq
        (hN.mono fun z hz => hA0 z hz)
  · apply HasCompactSupport.of_support_subset_isCompact hK
    intro x hx
    exact Classical.byContradiction fun hn =>
      hx (hA0 x hn)

end Falconer
