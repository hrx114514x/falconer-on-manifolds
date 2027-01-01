import Falconer.ActualAffineIntrinsicCalibration
import Falconer.MetricShiftedRadialIntrinsic
open Set Metric MeasureTheory ChartedSpace
open scoped Manifold InnerProductSpace ContDiff Topology BigOperators
namespace Falconer
noncomputable section
variable {E M : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E] [TopologicalSpace M] [T2Space M]
  [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) 1 M]
/-- The actual affine-coordinate radial potential, singular at its
pin, calibrates the full original intrinsic distance against every
global competitor, using the true affine chart prefix cost. -/
theorem intrinsic_affine_scaled_length_infimum_eq_radialPotential
    {Q:M→E→ℝ} {z:M} (o:E) (L:E≃L[ℝ] E) {R r m scale:ℝ}
    (hm:0 ≤ m) (hs:0 < scale)
    (hR:(fun u:E=>o+L u) '' closedBall (0:E) R⊆(chartAt E z).target)
    {G:E→E→L[ℝ] E} {T:E→E} {φ:E→ℝ}
    (hG:ContinuousOn G ((fun u:E=>o+L u) '' closedBall (0:E) R))
    (hG' : ContinuousOn (actualMetricAffinePullback G o L) (closedBall (0:E) R))
    (hφc:ContinuousOn φ (closedBall (0:E) R))
    (hφn:∀ u∈closedBall (0:E) R,0≤φ u)
    (hφ:∀ u∈closedBall (0:E) R,φ u≠0→HasFDerivAt φ (innerSL ℝ (actualMetricAffinePullback G o L u (T u))) u)
    (hp:∀ u∈closedBall (0:E) R,∀ v≠0,0 < ⟪actualMetricAffinePullback G o L u v,v⟫_ℝ)
    (hsy:∀ u∈closedBall (0:E) R,∀ v w,⟪actualMetricAffinePullback G o L u v,w⟫_ℝ=⟪actualMetricAffinePullback G o L u w,v⟫_ℝ)
    (hu:∀ u∈closedBall (0:E) R,φ u≠0→⟪actualMetricAffinePullback G o L u (T u),T u⟫_ℝ=1)
    (hlow:∀ u∈closedBall (0:E) R,∀ v,m*‖v‖ ≤ coordinateMetricSpeed (actualMetricAffinePullback G o L) u v)
    (hpull : ∀ u∈(fun u:E=>o+L u) '' closedBall (0:E) R,∀ v:E,
      ⟪G u v,v⟫_ℝ = scale^2 * Q ((chartAt E z).symm u)
        (mfderivWithin 𝓘(ℝ,E) 𝓘(ℝ,E) (extChartAt 𝓘(ℝ,E) z).symm
          (range (𝓘(ℝ,E))) u v))
    {γ:ℝ→E} (hmap:MapsTo γ (Icc 0 1) (closedBall (0:E) R))
    (hγ:∀ t∈Icc (0:ℝ) 1,ContDiffAt ℝ 1 γ t)
    (hstart:γ 0∈ball (0:E) R) (hsmall:‖γ 0‖ ≤ r)
    (hmargin:|φ (γ 1)-φ (γ 0)| ≤ m*(R-r))
    (hcost:(∫ t in (0:ℝ)..1,coordinateMetricSpeed (actualMetricAffinePullback G o L) (γ t) (deriv γ t))=
      |φ (γ 1)-φ (γ 0)|) :
    sInf ((fun P:IntrinsicPiecewisePath Q ((chartAt E z).symm (o+L (γ 0)))
      ((chartAt E z).symm (o+L (γ 1)))=>scale*P.length) '' univ)=|φ (γ 1)-φ (γ 0)| := by
  obtain ⟨P,hP⟩ := lift_smooth_affine_coordinate_path o L hs hR hG hpull hmap hγ
  apply phase_path_cost_infimum _ (φ (γ 1)-φ (γ 0)) _ P (hP.trans hcost)
  intro path
  let e := actualNormalizedPartialChart z o L
  have hRe : closedBall (0:E) R⊆e.target := fun u hu=>
    (actualNormalizedPartialChart_target z o L u).2 (hR (mem_image_of_mem _ hu))
  have h0 : e (path.path 0)=γ 0 := by
    rw [path.start]
    exact e.right_inv (hRe (hmap (by simp)))
  have h1 : e (path.path 1)=γ 1 := by
    rw [path.finish]
    exact e.right_inv (hRe (hmap (by simp)))
  have hstart' : path.path 0∈e.symm '' ball (0:E) R := by
    rw [path.start]
    exact ⟨γ 0,hstart,rfl⟩
  have hs' : ‖e (path.path 0)-(0:E)‖ ≤ r := by rw [h0,sub_zero]; exact hsmall
  have hmargin' : |φ (e (path.path 1))-φ (e (path.path 0))| ≤ m*(R-r) := by rw [h0,h1]; exact hmargin
  have H := chart_shifted_radial_le_of_piecewise_prefix e hm hRe hG' hφc hφn hφ hp hsy hu hlow
    zero_le_one path.continuous hstart' hs' hmargin'
    (fun c hc hpre=>path.affine_chart_prefix o L hs.le hR hc hpre hpull)
  simpa only [h0,h1] using H
end
end Falconer
