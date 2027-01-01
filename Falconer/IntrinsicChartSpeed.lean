import Falconer.CoordinateMetricCalibration
import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace

/-! Identifying intrinsic tangent speeds with the speed of one extended chart.
The tangent metric is supplied by its pullback identity. -/
open Set MeasureTheory ChartedSpace
open scoped Manifold InnerProductSpace BigOperators
namespace Falconer

variable {E H M : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I 1 M]

theorem extChartAt_tangent_of_coordinate_deriv
    {x : M} {γ : ℝ → M} {t : ℝ}
    (hγ : MDifferentiableAt 𝓘(ℝ, ℝ) I γ t)
    (hx : γ t ∈ (extChartAt I x).source) :
    (mfderivWithin 𝓘(ℝ, E) I (extChartAt I x).symm (range I) (extChartAt I x (γ t)))
      (deriv (extChartAt I x ∘ γ) t) =
      mfderiv 𝓘(ℝ, ℝ) I γ t (1 : ℝ) := by
  have hx' : γ t ∈ (chartAt H x).source := by
    rwa [← extChartAt_source (I := I)]
  have hcomp := mfderiv_comp t (mdifferentiableAt_extChartAt hx') hγ
  rw [mfderiv_eq_fderiv] at hcomp
  have hcoord : deriv (extChartAt I x ∘ γ) t =
      (mfderiv I 𝓘(ℝ, E) (extChartAt I x) (γ t)) (mfderiv 𝓘(ℝ, ℝ) I γ t (1 : ℝ)) := by
    have hd := congrArg (fun A : ℝ →L[ℝ] E ↦ A 1) hcomp
    simpa only [fderiv_deriv, ContinuousLinearMap.comp_apply] using hd
  rw [hcoord]
  have hh := congrArg (fun A : TangentSpace I (γ t) →L[ℝ] TangentSpace I (γ t) => A (mfderiv 𝓘(ℝ, ℝ) I γ t (1 : ℝ)))
    (mfderivWithin_extChartAt_symm_comp_mfderiv_extChartAt' hx)
  exact hh

theorem extChartAt_speed_eq_scaled_intrinsic
    {x : M} {γ : ℝ → M} {t : ℝ}
    (hγ : MDifferentiableAt 𝓘(ℝ, ℝ) I γ t)
    (hx : γ t ∈ (extChartAt I x).source)
    (G : E → E →L[ℝ] E) (Q : M → E → ℝ) {c : ℝ} (hc : 0 ≤ c)
    (hpull : ∀ v : E, ⟪G (extChartAt I x (γ t)) v,v⟫_ℝ =
      c^2 * Q (γ t)
        (mfderivWithin 𝓘(ℝ, E) I (extChartAt I x).symm (range I) (extChartAt I x (γ t)) v)) :
    coordinateMetricSpeed G (extChartAt I x (γ t)) (deriv (extChartAt I x ∘ γ) t) =
      c * Real.sqrt (Q (γ t) (mfderiv 𝓘(ℝ, ℝ) I γ t (1 : ℝ))) := by
  unfold coordinateMetricSpeed
  rw [hpull, extChartAt_tangent_of_coordinate_deriv hγ hx, Real.sqrt_mul (sq_nonneg c),
    Real.sqrt_sq hc]

/-- Compare the lengths on one piece. The endpoints carry no mass, so
neither chart derivative nor tangent speed needs to agree there. -/
theorem extChartAt_piece_length_eq_scaled_intrinsic
    {x : M} {γ : ℝ → M} {a b : ℝ} (hab : a ≤ b)
    (hγ : ∀ t ∈ Ioo a b, MDifferentiableAt 𝓘(ℝ, ℝ) I γ t)
    (hx : ∀ t ∈ Ioo a b, γ t ∈ (extChartAt I x).source)
    (G : E → E →L[ℝ] E) (Q : M → E → ℝ) {c : ℝ} (hc : 0 ≤ c)
    {v : ℝ → E} (hv : ∀ t ∈ Ioo a b, HasDerivAt (extChartAt I x ∘ γ) (v t) t)
    (hpull : ∀ t ∈ Ioo a b, ∀ w : E, ⟪G (extChartAt I x (γ t)) w,w⟫_ℝ =
      c^2 * Q (γ t)
        (mfderivWithin 𝓘(ℝ, E) I (extChartAt I x).symm (range I) (extChartAt I x (γ t)) w)) :
    (∫ t in a..b, coordinateMetricSpeed G (extChartAt I x (γ t)) (v t)) =
      c * ∫ t in a..b, Real.sqrt (Q (γ t) (mfderiv 𝓘(ℝ, ℝ) I γ t (1 : ℝ))) := by
  rw [← intervalIntegral.integral_const_mul]
  simp only [intervalIntegral.integral_of_le hab, integral_Ioc_eq_integral_Ioo]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro t ht
  dsimp only
  rw [← (hv t ht).deriv]
  exact extChartAt_speed_eq_scaled_intrinsic (hγ t ht) (hx t ht) G Q hc (hpull t ht)

theorem extChartAt_curve_hasDerivAt {x : M} {γ : ℝ → M} {t : ℝ}
    (hγ : MDifferentiableAt 𝓘(ℝ, ℝ) I γ t)
    (hx : γ t ∈ (extChartAt I x).source) :
    HasDerivAt (extChartAt I x ∘ γ) (deriv (extChartAt I x ∘ γ) t) t := by
  have hx' : γ t ∈ (chartAt H x).source := by rwa [← extChartAt_source (I := I)]
  have hd : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (extChartAt I x ∘ γ) t :=
    (mdifferentiableAt_extChartAt hx').comp t hγ
  exact hd.differentiableAt.hasDerivAt

/-- Summing the exact conversion requires no matching derivatives between
successive pieces. The same normalization is used throughout the chart. -/
theorem extChartAt_piece_sum_eq_scaled_intrinsic
    {x : M} {γ : ℕ → ℝ → M} {a b : ℕ → ℝ} {n : ℕ}
    (hab : ∀ i < n, a i ≤ b i)
    (hγ : ∀ i < n, ∀ t ∈ Ioo (a i) (b i), MDifferentiableAt 𝓘(ℝ, ℝ) I (γ i) t)
    (hx : ∀ i < n, ∀ t ∈ Ioo (a i) (b i), γ i t ∈ (extChartAt I x).source)
    (G : E → E →L[ℝ] E) (Q : M → E → ℝ) {c : ℝ} (hc : 0 ≤ c)
    (hpull : ∀ i < n, ∀ t ∈ Ioo (a i) (b i), ∀ w : E,
      ⟪G (extChartAt I x (γ i t)) w,w⟫_ℝ =
      c^2 * Q (γ i t)
        (mfderivWithin 𝓘(ℝ, E) I (extChartAt I x).symm (range I) (extChartAt I x (γ i t)) w)) :
    (∑ i ∈ Finset.range n, ∫ t in a i..b i,
        coordinateMetricSpeed G (extChartAt I x (γ i t)) (deriv (extChartAt I x ∘ γ i) t)) =
      c * ∑ i ∈ Finset.range n, ∫ t in a i..b i,
        Real.sqrt (Q (γ i t) (mfderiv 𝓘(ℝ, ℝ) I (γ i) t (1 : ℝ))) := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hn := Finset.mem_range.mp hi
  exact extChartAt_piece_length_eq_scaled_intrinsic (hab i hn) (hγ i hn) (hx i hn)
    G Q hc (fun t ht ↦ extChartAt_curve_hasDerivAt (hγ i hn t ht) (hx i hn t ht)) (hpull i hn)

end Falconer
