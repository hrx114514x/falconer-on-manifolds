import Falconer.NormalFirstExit
import Mathlib.Topology.PartialHomeomorph
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! A chart can read coordinates up to the first exit without reading
the continuation. The first-exit endpoint belongs to the coordinate sphere. -/
open Set Metric
namespace Falconer

variable {M E : Type*} [TopologicalSpace M] [T2Space M]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem chart_closed_ball_first_exit (e : PartialHomeomorph M E)
    {R : ℝ} (hR : closedBall (0:E) R ⊆ e.target)
    {a b : ℝ} {γ : ℝ → M}
    (hγ : ContinuousOn γ (Icc a b))
    (hstart : γ a ∈ e.symm '' ball (0:E) R) :
    (MapsTo γ (Icc a b) (e.symm '' closedBall (0:E) R)) ∨
    ∃ c ∈ Ioc a b,
      (∀ t ∈ Ico a c, γ t ∈ e.symm '' ball (0:E) R) ∧
      MapsTo γ (Icc a c) (e.symm '' closedBall (0:E) R) ∧
      γ c ∈ e.source ∧ ‖e (γ c)‖ = R := by
  let U := e.symm '' ball (0:E) R
  let B := e.symm '' closedBall (0:E) R
  have hsub : U ⊆ B := image_mono ball_subset_closedBall
  have hopen : IsOpen U :=
    e.isOpen_image_symm_of_subset_target isOpen_ball (ball_subset_closedBall.trans hR)
  have hclosed : IsClosed B :=
    ((isCompact_closedBall (0:E) R).image_of_continuousOn (e.continuousOn_symm.mono hR)).isClosed
  have hcl : closure U ⊆ B := closure_minimal hsub hclosed
  by_cases hm : MapsTo γ (Icc a b) U
  · exact Or.inl (hm.mono_right hsub)
  · have hout : ∃ t ∈ Icc a b, γ t ∉ U := by
      unfold MapsTo at hm
      push_neg at hm
      exact hm
    obtain ⟨c,hc,hpre,hccl,hcout⟩ := exists_first_exit hopen hγ hstart hout
    refine Or.inr ⟨c,hc,hpre,?_,?_,?_⟩
    · intro t ht
      rcases eq_or_lt_of_le ht.2 with rfl | hlt
      · exact hcl hccl
      · exact hsub (hpre t ⟨ht.1,hlt⟩)
    · obtain ⟨z,hz,h⟩ := hcl hccl
      rw [← h]
      exact e.map_target (hR hz)
    · obtain ⟨z,hz,h⟩ := hcl hccl
      rw [← h,e.right_inv (hR hz)]
      have hn : ‖z‖ ≤ R := by simpa [mem_closedBall,dist_zero_right] using hz
      apply le_antisymm hn
      by_contra! hn'
      exact hcout ⟨z,by simpa [mem_ball,dist_zero_right] using hn',h⟩

end Falconer
