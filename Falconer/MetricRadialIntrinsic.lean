import Falconer.MetricRadialCalibration
import Falconer.IntrinsicLengthBridge

/-! Actual global path competitors for a radial potential with a singular
pin. The only place the unit differential is used is away from its zero
set; the chart first-exit bound still handles global reentry. -/
open Set Metric MeasureTheory ChartedSpace
open scoped Manifold InnerProductSpace BigOperators
namespace Falconer
section Chart
variable {M : Type*} {E : Type} [TopologicalSpace M] [T2Space M]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

theorem chart_radial_le_of_piecewise_prefix
    (e : PartialHomeomorph M E)
    {R r m : ℝ} (hm : 0 ≤ m) (hR : closedBall (0:E) R ⊆ e.target)
    {G : E → E →L[ℝ] E} {T : E → E} {φ : E → ℝ}
    (hG : ContinuousOn G (closedBall (0:E) R))
    (hφc : ContinuousOn φ (closedBall (0:E) R))
    (hφn : ∀ u ∈ closedBall (0:E) R, 0 ≤ φ u)
    (hφ : ∀ x ∈ closedBall (0:E) R, φ x ≠ 0 → HasFDerivAt φ (innerSL ℝ (G x (T x))) x)
    (hp : ∀ x ∈ closedBall (0:E) R, ∀ v ≠ 0, 0 < ⟪G x v,v⟫_ℝ)
    (hsy : ∀ x ∈ closedBall (0:E) R, ∀ v w, ⟪G x v,w⟫_ℝ = ⟪G x w,v⟫_ℝ)
    (hu : ∀ x ∈ closedBall (0:E) R, φ x ≠ 0 → ⟪G x (T x),T x⟫_ℝ = 1)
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
    have h := P.radialPotential_le_sum hG hφc hφn hφ hp hsy hu hmap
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

end Chart
section Intrinsic
variable {E M : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace M] [T2Space M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ,E) 1 M]

theorem IntrinsicPiecewisePath.radialPotential_bound {Q : M → E → ℝ} {x y z : M}
    (P : IntrinsicPiecewisePath Q x y)
    {R r m scale : ℝ} (hm : 0 ≤ m) (hs : 0 ≤ scale)
    (hR : closedBall (0:E) R ⊆ (chartAt E z).target)
    {G : E → E →L[ℝ] E} {T : E → E} {φ : E → ℝ}
    (hG : ContinuousOn G (closedBall (0:E) R))
    (hφc : ContinuousOn φ (closedBall (0:E) R))
    (hφn : ∀ u ∈ closedBall (0:E) R, 0 ≤ φ u)
    (hφ : ∀ u ∈ closedBall (0:E) R, φ u ≠ 0 → HasFDerivAt φ (innerSL ℝ (G u (T u))) u)
    (hp : ∀ u ∈ closedBall (0:E) R, ∀ v ≠ 0, 0 < ⟪G u v,v⟫_ℝ)
    (hsy : ∀ u ∈ closedBall (0:E) R, ∀ v w, ⟪G u v,w⟫_ℝ = ⟪G u w,v⟫_ℝ)
    (hu : ∀ u ∈ closedBall (0:E) R, φ u ≠ 0 → ⟪G u (T u),T u⟫_ℝ = 1)
    (hlow : ∀ u ∈ closedBall (0:E) R, ∀ v, m*‖v‖ ≤ coordinateMetricSpeed G u v)
    (hpull : ∀ u ∈ closedBall (0:E) R, ∀ v : E,
      ⟪G u v,v⟫_ℝ = scale^2 * Q ((chartAt E z).symm u)
        (mfderivWithin 𝓘(ℝ,E) 𝓘(ℝ,E) (extChartAt 𝓘(ℝ,E) z).symm
          (range (𝓘(ℝ,E))) u v))
    (hx : x ∈ (chartAt E z).symm '' ball (0:E) R)
    (hxr : ‖chartAt E z x‖ ≤ r)
    (hmargin : |φ (chartAt E z y) - φ (chartAt E z x)| ≤ m*(R-r)) :
    |φ (chartAt E z y) - φ (chartAt E z x)| ≤ scale * P.length := by
  have hmar : |φ (chartAt E z (P.path 1)) - φ (chartAt E z (P.path 0))| ≤ m*(R-r) := by
    simpa only [P.start,P.finish] using hmargin
  have hh := chart_radial_le_of_piecewise_prefix (chartAt E z) hm hR hG hφc hφn hφ hp hsy hu hlow
    zero_le_one P.continuous (P.start.symm ▸ hx) (P.start.symm ▸ hxr) hmar
    (fun c hc hpre ↦ P.chart_prefix hR hc hpre hs hpull)
  simpa only [P.start,P.finish] using hh

theorem intrinsic_scaled_length_infimum_eq_radialPotential
    {Q : M → E → ℝ} {z : M} {R r m scale : ℝ}
    (hm : 0 ≤ m) (hs : 0 < scale)
    (hR : closedBall (0:E) R ⊆ (chartAt E z).target)
    {G : E → E →L[ℝ] E} {T : E → E} {φ : E → ℝ}
    (hG : ContinuousOn G (closedBall (0:E) R))
    (hφc : ContinuousOn φ (closedBall (0:E) R))
    (hφn : ∀ u ∈ closedBall (0:E) R, 0 ≤ φ u)
    (hφ : ∀ u ∈ closedBall (0:E) R, φ u ≠ 0 → HasFDerivAt φ (innerSL ℝ (G u (T u))) u)
    (hp : ∀ u ∈ closedBall (0:E) R, ∀ v ≠ 0, 0 < ⟪G u v,v⟫_ℝ)
    (hsy : ∀ u ∈ closedBall (0:E) R, ∀ v w, ⟪G u v,w⟫_ℝ = ⟪G u w,v⟫_ℝ)
    (hu : ∀ u ∈ closedBall (0:E) R, φ u ≠ 0 → ⟪G u (T u),T u⟫_ℝ = 1)
    (hlow : ∀ u ∈ closedBall (0:E) R, ∀ v, m*‖v‖ ≤ coordinateMetricSpeed G u v)
    (hpull : ∀ u ∈ closedBall (0:E) R, ∀ v : E,
      ⟪G u v,v⟫_ℝ = scale^2 * Q ((chartAt E z).symm u)
        (mfderivWithin 𝓘(ℝ,E) 𝓘(ℝ,E) (extChartAt 𝓘(ℝ,E) z).symm
          (range (𝓘(ℝ,E))) u v))
    {γ : ℝ → E} (hmap : MapsTo γ (Icc 0 1) (closedBall (0:E) R))
    (hγ : ∀ t ∈ Icc (0:ℝ) 1, ContDiffAt ℝ 1 γ t)
    (hstart : γ 0 ∈ ball (0:E) R) (hsmall : ‖γ 0‖ ≤ r)
    (hmargin : |φ (γ 1) - φ (γ 0)| ≤ m*(R-r))
    (hcost : (∫ t in (0:ℝ)..1, coordinateMetricSpeed G (γ t) (deriv γ t)) =
      |φ (γ 1) - φ (γ 0)|) :
    sInf ((fun P : IntrinsicPiecewisePath Q ((chartAt E z).symm (γ 0))
      ((chartAt E z).symm (γ 1)) ↦ scale * P.length) '' univ) =
      |φ (γ 1) - φ (γ 0)| := by
  obtain ⟨P,hP⟩ := lift_smooth_coordinate_path hs hR hG hpull hmap hγ
  apply phase_path_cost_infimum _ (φ (γ 1) - φ (γ 0)) _ P (hP.trans hcost)
  intro path
  have h0 := (chartAt E z).right_inv (hR (hmap (by simp : (0:ℝ) ∈ Icc 0 1)))
  have h1 := (chartAt E z).right_inv (hR (hmap (by simp : (1:ℝ) ∈ Icc 0 1)))
  have h0' : (chartAt E z).symm (γ 0) ∈ (chartAt E z).symm '' ball (0:E) R :=
    ⟨γ 0,hstart,rfl⟩
  have hh := path.radialPotential_bound hm hs.le hR hG hφc hφn hφ hp hsy hu hlow hpull h0'
    (by simpa only [h0] using hsmall) (by simpa only [h0,h1] using hmargin)
  simpa only [h0,h1] using hh

end Intrinsic
end Falconer
