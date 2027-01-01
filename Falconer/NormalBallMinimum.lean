import Falconer.NormalFirstExit
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-! A chart length calibration for competitors which may leave and
re-enter the smaller normal ball. -/
open Set MeasureTheory
namespace Falconer

theorem intervalLength_prefix_le {a c b : ℝ} {speed : ℝ → ℝ}
    (hac : a ≤ c) (hcb : c ≤ b) (hi : IntervalIntegrable speed volume a b)
    (hn : ∀ t ∈ Icc a b, 0 ≤ speed t) :
    (∫ t in a..c, speed t) ≤ ∫ t in a..b, speed t := by
  have hab := hac.trans hcb
  have h₁ : IntervalIntegrable speed volume a c := hi.mono_set (by
    rw [uIcc_of_le hac, uIcc_of_le hab]; exact Icc_subset_Icc_right hcb)
  have h₂ : IntervalIntegrable speed volume c b := hi.mono_set (by
    rw [uIcc_of_le hcb, uIcc_of_le hab]; exact Icc_subset_Icc_left hac)
  have hn₂ : 0 ≤ ∫ t in c..b, speed t :=
    intervalIntegral.integral_nonneg hcb (fun t ht ↦ hn t ⟨hac.trans ht.1,ht.2⟩)
  linarith [intervalIntegral.integral_add_adjacent_intervals h₁ h₂]

/-- A single lower bound for all competitors. A path outside the inner
normal ball pays at least the full ball radius, even if it re-enters. -/
theorem normalBall_competitor_length_least
    {X : Type*} [TopologicalSpace X] {U D : Set X}
    (hU : IsOpen U) (hD : closure U ⊆ D)
    {γ : ℝ → X} {a b : ℝ} (hab : a ≤ b)
    (hγ : ContinuousOn γ (Icc a b)) (ha : γ a ∈ U)
    {R : ℝ} {radius : X → ℝ}
    (hboundary : ∀ z ∈ closure U, z ∉ U → radius z = R)
    (hinside : radius (γ b) ≤ R)
    {speed : ℝ → ℝ} (hint : IntervalIntegrable speed volume a b)
    (hn : ∀ t ∈ Icc a b, 0 ≤ speed t)
    (hcal : ∀ c ∈ Icc a b, MapsTo γ (Icc a c) D →
      radius (γ c) ≤ ∫ t in a..c, speed t) :
    radius (γ b) ≤ ∫ t in a..b, speed t := by
  by_cases h : MapsTo γ (Icc a b) U
  · exact hcal b ⟨hab,le_rfl⟩ (fun t ht ↦ hD (subset_closure (h ht)))
  · have hout : ∃ t ∈ Icc a b, γ t ∉ U := by
      unfold MapsTo at h
      push_neg at h
      exact h
    obtain ⟨c,hc,hpre,hcl,hout⟩ := exists_first_exit hU hγ ha hout
    have hmaps : MapsTo γ (Icc a c) D := by
      intro t ht
      rcases eq_or_lt_of_le ht.2 with rfl | hlt
      · exact hD hcl
      · exact hD (subset_closure (hpre t ⟨ht.1,hlt⟩))
    have hb' := hcal c ⟨hc.1.le,hc.2⟩ hmaps
    rw [hboundary _ hcl hout] at hb'
    exact hinside.trans (hb'.trans (intervalLength_prefix_le hc.1.le hc.2 hint hn))

theorem normalBall_closure_in_larger_chart
    {X : Type*} [TopologicalSpace X] [T2Space X]
    {U K D : Set X} (hK : IsCompact K) (hUK : U ⊆ K) (hKD : K ⊆ D) :
    closure U ⊆ D :=
  (closure_minimal hUK hK.isClosed).trans hKD

theorem normalBall_exit_radius_eq
    {X : Type*} [TopologicalSpace X] [T2Space X]
    {U K D : Set X} {radius : X → ℝ} {R : ℝ}
    (hU : U = D ∩ {z | radius z < R})
    (hK : IsCompact K) (hUK : U ⊆ K) (hKD : K ⊆ D)
    (hKrad : ∀ z ∈ K, radius z ≤ R) {z : X}
    (hz : z ∈ closure U) (hzu : z ∉ U) :
    radius z = R := by
  have hk := closure_minimal hUK hK.isClosed hz
  apply le_antisymm (hKrad z hk)
  exact le_of_not_gt (fun hr ↦ hzu (hU.symm ▸ ⟨hKD hk,hr⟩))

/-- The real infimum is attained by the radial competitor when it realizes
the calibrated value. This lemma does not choose a manifold path space. -/
theorem radial_path_cost_infimum {P : Type*} (cost : P → ℝ) {r : ℝ}
    (hcal : ∀ p, r ≤ cost p) (radial : P) (hr : cost radial = r) :
    sInf (cost '' (univ : Set P)) = r := by
  have hn : cost radial ∈ cost '' (univ : Set P) := ⟨radial, mem_univ _, rfl⟩
  have hb : BddBelow (cost '' (univ : Set P)) := ⟨r, by
    rintro _ ⟨p,_,rfl⟩
    exact hcal p⟩
  refine le_antisymm ((csInf_le hb hn).trans_eq hr) (le_csInf ⟨_,hn⟩ ?_)
  rintro _ ⟨p,_,rfl⟩
  exact hcal p

end Falconer
