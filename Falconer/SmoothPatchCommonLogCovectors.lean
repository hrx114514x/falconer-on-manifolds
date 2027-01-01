import Falconer.SmoothPatchMixedActual
import Falconer.SmoothPatchDirectionActual
import Falconer.CoordinateMetricInverse
import Falconer.AngularExtrema
import Falconer.RadialEuclideanTwoCap
import Mathlib.Analysis.Calculus.LocalExtr.Basic

open Set Filter Metric
open scoped Topology ContDiff InnerProductSpace
namespace Falconer
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]

/-- Equality of derivatives at a local touching point: the positive
distance phase need not be differentiated through a chosen maximizer. -/
theorem smoothPatch_touching_deriv_eq
    (f g : E → ℝ) (x : E) (F G : E →L[ℝ] ℝ)
    (hf : HasFDerivAt f F x) (hg : HasFDerivAt g G x)
    (h : ∀ᶠ y in 𝓝 x, g y ≤ f y) (he : f x = g x) :
    F = G := by
  have hmin : IsLocalMin (fun y => f y-g y) x := by
    filter_upwards [h] with y hy
    change f x-g x ≤ f y-g y
    rw [he,sub_self]
    exact sub_nonneg.mpr hy
  exact sub_eq_zero.mp (hmin.hasFDerivAt_eq_zero (hf.sub hg))

/-- On a true symmetric distance collar the initial endpoint partial
derivative is exactly the negative metric covector of the real Log
direction. Both equations use the same Log, Ray and distance observable. -/
theorem smoothPatch_distance_initial_row
    (G : E → E →L[ℝ] E) (Log W : E × E → E)
    (D : E × E → ℝ) (V : Set (E × E)) (hV : IsOpen V)
    (hSwap : MapsTo Prod.swap V V)
    (hLaw : ∀ p ∈ V, D p = coordinateMetricSpeed G p.2 (Log (p.2,p.1)))
    (hpos : ∀ p ∈ V, 0 < coordinateMetricSpeed G p.1 (Log p))
    (hRev : ∀ p ∈ V, Log (p.2,p.1) = -W p)
    (hGauss : ∀ p ∈ V, HasFDerivAt
      (fun z => coordinateMetricSpeed G p.1 (Log (p.1,z)))
      (innerSL ℝ (G p.2 ((coordinateMetricSpeed G p.1 (Log p))⁻¹ • W p))) p.2)
    (hUnit : ∀ p ∈ V, ⟪G p.2 ((coordinateMetricSpeed G p.1 (Log p))⁻¹ • W p),
      (coordinateMetricSpeed G p.1 (Log p))⁻¹ • W p⟫_ℝ = 1)
    (x y : E) (hxy : (x,y) ∈ V) :
    HasFDerivAt (fun u => D (u,y))
      (-(innerSL ℝ (G x (smoothPatchMetricDirection G Log (x,y))))) x ∧
    HasFDerivAt (fun v => D (x,v))
      (-(innerSL ℝ (G y (smoothPatchMetricDirection G Log (y,x))))) y := by
  have hyx := hSwap hxy
  have hsym (p : E × E) (hp : p ∈ V) :
      coordinateMetricSpeed G p.1 (Log p) = coordinateMetricSpeed G p.2 (Log (p.2,p.1)) :=
    smoothPatch_reverse_radius_eq G Log p.1 p.2 (W p) (hpos p hp) (hRev p hp) (hUnit p hp)
  have hD₁ : (fun u => D (u,y)) =ᶠ[𝓝 x] fun u => coordinateMetricSpeed G y (Log (y,u)) := by
    filter_upwards [((continuous_id.prodMk continuous_const).continuousAt : ContinuousAt (fun u : E => (u,y)) x).eventually_mem
      (hV.mem_nhds hxy)] with u hu
    exact hLaw _ hu
  have hD₂ : (fun v => D (x,v)) =ᶠ[𝓝 y] fun v => coordinateMetricSpeed G x (Log (x,v)) := by
    filter_upwards [((continuous_const.prodMk continuous_id).continuousAt : ContinuousAt (fun v : E => (x,v)) y).eventually_mem
      (hV.mem_nhds hxy)] with v hv
    exact (hLaw _ hv).trans (hsym (x,v) hv).symm
  have h₁ := (hGauss (y,x) hyx).congr_of_eventuallyEq hD₁
  have h₂ := (hGauss (x,y) hxy).congr_of_eventuallyEq hD₂
  have hW₁ : W (y,x) = -Log (x,y) := by rw [hRev (y,x) hyx,neg_neg]
  have hW₂ : W (x,y) = -Log (y,x) := by rw [hRev (x,y) hxy,neg_neg]
  rw [hW₁,hsym (y,x) hyx] at h₁
  rw [hW₂,hsym (x,y) hxy] at h₂
  simpa [smoothPatchMetricDirection,smul_neg,map_neg] using And.intro h₁ h₂

/-- Any positively touching common parameter identifies each spatial
eikonal covector with the correct signed original Log covector. This
does not assume the geodesic at the two pins has the same coordinate
vector. The positive stationary parameter is kept fixed while taking
the spatial derivatives. -/
theorem smoothPatch_common_phase_log_covectors
    (G : E → E →L[ℝ] E) (Log : E × E → E) (D : E × E → ℝ)
    (Φ : E × E → ℝ) (q x y : E)
    (hx : HasFDerivAt (fun u => D (u,y))
      (-(innerSL ℝ (G x (smoothPatchMetricDirection G Log (x,y))))) x)
    (hy : HasFDerivAt (fun v => D (x,v))
      (-(innerSL ℝ (G y (smoothPatchMetricDirection G Log (y,x))))) y)
    (Lx Ly : E →L[ℝ] ℝ)
    (hΦx : HasFDerivAt (fun u => Φ (q,u)) Lx x)
    (hΦy : HasFDerivAt (fun v => Φ (q,v)) Ly y)
    (hdomx : ∀ᶠ u in 𝓝 x, Φ (q,y)-Φ (q,u) ≤ D (u,y))
    (hdomy : ∀ᶠ v in 𝓝 y, Φ (q,v)-Φ (q,x) ≤ D (x,v))
    (he : D (x,y) = Φ (q,y)-Φ (q,x)) :
    Lx = innerSL ℝ (G x (smoothPatchMetricDirection G Log (x,y))) ∧
    Ly = -(innerSL ℝ (G y (smoothPatchMetricDirection G Log (y,x)))) := by
  have hdx : HasFDerivAt (fun u => Φ (q,y)-Φ (q,u)) (-Lx) x := by
    simpa using (hasFDerivAt_const (𝕜 := ℝ) (Φ (q,y)) x).sub hΦx
  have hdy : HasFDerivAt (fun v => Φ (q,v)-Φ (q,x)) Ly y := by
    simpa using hΦy.sub (hasFDerivAt_const (𝕜 := ℝ) (Φ (q,x)) y)
  have h₁ := smoothPatch_touching_deriv_eq _ _ x _ _ hx hdx hdomx he
  have h₂ := smoothPatch_touching_deriv_eq _ _ y _ _ hy hdy hdomy he
  exact ⟨neg_injective h₁.symm,h₂.symm⟩

end Falconer
