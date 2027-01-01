import Falconer.ChartPiecewiseExit
import Falconer.PiecewiseCalibration

/-! A local chart comparison for a global class of piecewise paths.
The only path-space input is the coordinate prefix interface: prefixes
which stay in the closed chart ball have finite coordinate pieces whose
cost is no greater than the complete path's cost. -/
open Set Metric MeasureTheory
open scoped InnerProductSpace BigOperators
namespace Falconer

variable {M : Type*} {E : Type} [TopologicalSpace M] [T2Space M]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Calibrate every competitor using either all its pieces in the chart
or only the prefix ending on the coordinate sphere. -/
theorem chart_phase_le_of_piecewise_prefix
    (e : PartialHomeomorph M E)
    {R r m : ℝ} (hm : 0 ≤ m) (hR : closedBall (0:E) R ⊆ e.target)
    {G : E → E →L[ℝ] E} {T : E → E} {φ : E → ℝ}
    (hG : ContinuousOn G (closedBall (0:E) R))
    (hT : ContinuousOn T (closedBall (0:E) R))
    (hφ : ∀ x ∈ closedBall (0:E) R, HasFDerivAt φ (innerSL ℝ (G x (T x))) x)
    (hp : ∀ x ∈ closedBall (0:E) R, ∀ v ≠ 0, 0 < ⟪G x v,v⟫_ℝ)
    (hsy : ∀ x ∈ closedBall (0:E) R, ∀ v w, ⟪G x v,w⟫_ℝ = ⟪G x w,v⟫_ℝ)
    (hu : ∀ x ∈ closedBall (0:E) R, ⟪G x (T x),T x⟫_ℝ = 1)
    (hlow : ∀ x ∈ closedBall (0:E) R, ∀ v, m*‖v‖ ≤ coordinateMetricSpeed G x v)
    {a b : ℝ} (hab : a ≤ b) {γ : ℝ → M}
    (hγ : ContinuousOn γ (Icc a b))
    (ha : γ a ∈ e.symm '' ball (0:E) R)
    (har : ‖e (γ a)‖ ≤ r) {L : ℝ}
    (hmargin : |φ (e (γ b)) - φ (e (γ a))| ≤ m*(R-r))
    (hprefix : ∀ c ∈ Icc a b, MapsTo γ (Icc a c) (e.symm '' closedBall (0:E) R) →
      ∃ (n : ℕ) (p : ℕ → E) (P : CoordinatePieces n p),
        p 0 = e (γ a) ∧ p n = e (γ c) ∧
        (∀ i < n, MapsTo (P.γ i) (Icc (P.a i) (P.b i)) (closedBall (0:E) R)) ∧
        (∑ i ∈ Finset.range n, ∫ (t : ℝ) in P.a i..P.b i,
          coordinateMetricSpeed (E := E) G (P.γ i t) (P.v i t)) ≤ L) :
    |φ (e (γ b)) - φ (e (γ a))| ≤ L := by
  rcases chart_closed_ball_first_exit e hR hγ ha with h | ⟨c,hc,_,hpre,_,hn⟩
  · obtain ⟨n,p,P,h₀,h₁,hmap,hL⟩ := hprefix b ⟨hab,le_rfl⟩ h
    have h := P.phase_le_sum hG hT hφ hp hsy hu hmap
    rw [h₀,h₁] at h
    exact h.trans hL
  · obtain ⟨n,p,P,h₀,h₁,hmap,hL⟩ := hprefix c ⟨hc.1.le,hc.2⟩ hpre
    let speed : ℕ → ℝ → ℝ := fun i t ↦ coordinateMetricSpeed (E := E) G (P.γ i t) (P.v i t)
    have hcont (i : ℕ) (hi : i < n) :
        ContinuousOn (speed i) (Icc (P.a i) (P.b i)) := by
      exact (((hG.comp (P.continuous i hi) (hmap i hi)).clm_apply
        (P.velocity i hi)).inner (P.velocity i hi)).sqrt
    have hin (i : ℕ) (hi : i < n) : IntervalIntegrable (speed i) volume (P.a i) (P.b i) :=
      (uIcc_of_le (P.ordered i hi) ▸ hcont i hi).intervalIntegrable
    apply P.phase_le_of_exit_prefix speed hm
      (h₀.symm ▸ har) (h₁.symm ▸ hn.ge) hin ?_ hmargin hL
    intro i hi t ht
    exact hlow _ (hmap i hi (Ioo_subset_Icc_self ht)) _

end Falconer
