import Mathlib.Topology.Order.Compact
import Mathlib.Topology.ClusterPt
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Tactic

open Set Filter
open scoped Topology

namespace Falconer

/-- Close the support only after restricting to the compact parameter piece
times the angular sphere. This avoids introducing spurious support outside
the parameter piece. -/
def morseRemoteSupport {X : Type*} [TopologicalSpace X] (K : Set X)
    (plus minus : X → ℝ) : Set X :=
  closure (K ∩ {x | 1 - plus x - minus x ≠ 0})

theorem isCompact_morseRemoteSupport {X : Type*} [TopologicalSpace X] [T2Space X]
    {K : Set X} (hK : IsCompact K) (plus minus : X → ℝ) :
    IsCompact (morseRemoteSupport K plus minus) :=
  hK.of_isClosed_subset isClosed_closure
    (closure_minimal inter_subset_left hK.isClosed)

/-- At each critical point the corresponding cap is identically one nearby
and the other is identically zero there. Two orientations are allowed.
Compactness then gives a uniform nonstationarity floor. -/
theorem morseRemoteSupport_gradient_floor {X Y : Type*} [TopologicalSpace X]
    [T2Space X] [NormedAddCommGroup Y] {K : Set X} (hK : IsCompact K)
    (plus minus : X → ℝ) (G : X → Y) (hG : ContinuousOn G K)
    (hcrit : ∀ x ∈ K, G x = 0 →
      ((∀ᶠ y in 𝓝 x, plus y = 1 ∧ minus y = 0) ∨
       (∀ᶠ y in 𝓝 x, plus y = 0 ∧ minus y = 1))) :
    ∃ c > (0 : ℝ), ∀ x ∈ morseRemoteSupport K plus minus, c ≤ ‖G x‖ := by
  let T := morseRemoteSupport K plus minus
  have hTK : T ⊆ K := closure_minimal inter_subset_left hK.isClosed
  have hT := isCompact_morseRemoteSupport hK plus minus
  have hpos (x : X) (hx : x ∈ T) : 0 < ‖G x‖ := by
    apply norm_pos_iff.mpr
    intro hz
    have hzero : ∀ᶠ y in 𝓝 x, 1 - plus y - minus y = 0 := by
      rcases hcrit x (hTK hx) hz with hp | hm
      · filter_upwards [hp] with y hy
        simp [hy.1, hy.2]
      · filter_upwards [hm] with y hy
        simp [hy.1, hy.2]
    have hn : x ∉ closure (K ∩ {y | 1 - plus y - minus y ≠ 0}) := by
      intro hc
      obtain ⟨y, hy⟩ := mem_closure_iff_nhds.mp hc _ hzero
      exact hy.2.2 hy.1
    exact hn hx
  by_cases hne : T.Nonempty
  · obtain ⟨x, hx, hm⟩ := hT.exists_isMinOn hne (hG.norm.mono hTK)
    exact ⟨‖G x‖, hpos x hx, fun y hy => hm hy⟩
  · exact ⟨1, zero_lt_one, fun x hx => (hne ⟨x, hx⟩).elim⟩

/-- It suffices to supply separate open neighborhoods of the two critical
graphs. This hypothesis is convenient for target-space plateau cutoffs. -/
theorem morseRemoteSupport_gradient_floor_of_open {X Y : Type*} [TopologicalSpace X]
    [T2Space X] [NormedAddCommGroup Y] {K U V : Set X} (hK : IsCompact K)
    (plus minus : X → ℝ) (G : X → Y) (hG : ContinuousOn G K)
    (hU : IsOpen U) (hV : IsOpen V)
    (hplus : ∀ x ∈ U, plus x = 1 ∧ minus x = 0)
    (hminus : ∀ x ∈ V, plus x = 0 ∧ minus x = 1)
    (hcrit : ∀ x ∈ K, G x = 0 → x ∈ U ∪ V) :
    ∃ c > (0 : ℝ), ∀ x ∈ morseRemoteSupport K plus minus, c ≤ ‖G x‖ := by
  apply morseRemoteSupport_gradient_floor hK plus minus G hG
  intro x hx hg
  rcases hcrit x hx hg with hu | hv
  · exact Or.inl (Filter.mem_of_superset (hU.mem_nhds hu) fun y hy => hplus y hy)
  · exact Or.inr (Filter.mem_of_superset (hV.mem_nhds hv) fun y hy => hminus y hy)

end Falconer
