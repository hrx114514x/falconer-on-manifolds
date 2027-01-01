import Falconer.KoszulGauss
import Falconer.NormalAngularTransport

/-! Angular footprint of the inverse phase, by transporting the first
variation to signed time zero instead of differentiating the eikonal. -/
open Set Filter
open scoped InnerProductSpace ContDiff Topology
namespace Falconer
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E]

theorem inverse_phase_metric_angular_footprint
    {G : E → E →L[ℝ] E} {q : ℝ × ℝ → E} {U : Set E}
    (hU : IsOpen U) (hG : ContDiffOn ℝ ∞ G U)
    (hpos : ∀ x ∈ U, ∀ v ≠ 0, 0 < ⟪G x v,v⟫_ℝ)
    (hsym : ∀ x ∈ U, ∀ v w, ⟪G x v,w⟫_ℝ = ⟪G x w,v⟫_ℝ)
    {I O : Set ℝ} (hI : IsOpen I) (hIc : Convex ℝ I) (hO : IsOpen O)
    {s t : ℝ} (hs : s ∈ O) (h0 : (0 : ℝ) ∈ I) (ht : t ∈ I)
    (hq : ∀ r ∈ O, ∀ u ∈ I, ContDiffAt ℝ 2 q (r,u) ∧ q (r,u) ∈ U)
    (hode : ∀ r ∈ O, ∀ u ∈ I,
      HasDerivAt (rayVelocity q r)
        (-coordinateChristoffel (G (q (r,u))).inverse (fderiv ℝ G (q (r,u)))
          (rayVelocity q r u) (rayVelocity q r u)) u)
    {θ : ℝ → E} {hd : E} (hθ : HasDerivAt θ hd s)
    (hfoot : ∀ᶠ r in 𝓝 s, ⟪θ r,q (r,0)⟫_ℝ = 0)
    (hnormal : ∀ r ∈ O, rayVelocity q r 0 = movingMetricNormal
      (G (q (r,0))).inverse (θ r))
    (hangle : ∀ r ∈ O, 0 < ⟪θ r,(G (q (r,0))).inverse (θ r)⟫_ℝ)
    {φ : E × E → ℝ} {D : (E × E) →L[ℝ] ℝ}
    (hφ : HasFDerivAt φ D (q (s,t),θ s))
    (hconst : ∀ᶠ r in 𝓝 s, φ (q (r,t),θ r) = φ (q (s,t),θ s))
    (hspatial : ∀ w, D (w,0) = ⟪G (q (s,t)) (rayVelocity q s t),w⟫_ℝ) :
    D (0,hd) = (Real.sqrt ⟪θ s,(G (q (s,0))).inverse (θ s)⟫_ℝ)⁻¹ *
      ⟪q (s,0),hd⟫_ℝ := by
  have hinv (r : ℝ) (hr : r ∈ O) :
      ∀ w, G (q (r,0)) ((G (q (r,0))).inverse w) = w :=
    metric_inverse_spec _ (hpos _ (hq r hr 0 h0).2)
  have hinit : HasDerivAt (fun r ↦ raySpeedSq G q r 0) (2 * 0) s := by
    rw [mul_zero]
    apply (hasDerivAt_const s (1 : ℝ)).congr_of_eventuallyEq
    filter_upwards [hO.mem_nhds hs] with r hr
    exact (show raySpeedSq G q r 0 = 1 by
      rw [raySpeedSq, hnormal r hr]
      exact movingMetricNormal_unit _ _ _ (hinv r hr _) (hangle r hr))
  have hp := hasDerivAt_ray_variation ((hq s hs 0 h0).1.differentiableAt (by norm_num))
  have hz := hasDerivAt_ray_variation ((hq s hs t ht).1.differentiableAt (by norm_num))
  have hpair := metric_gauss_family_from_initial_speed hU hG hpos hsym hI hIc hO
    hs h0 hq hode hinit ht
  apply inverse_phase_angular_foot (G (q (s,t))) (G (q (s,0))) (G (q (s,0))).inverse
    hφ hz hθ hp hconst hfoot hspatial _ (hinv s hs _)
  dsimp [rayGaussPair] at hpair
  simpa only [mul_zero, add_zero, hnormal s hs] using hpair

/-- For a variation of the foot at fixed direction, the chart's transverse
derivative is orthogonal to the terminal velocity in the true metric. -/
theorem metricNormalRay_fixedAngle_orthogonal
    {G : E → E →L[ℝ] E} {q : ℝ × ℝ → E} {U : Set E}
    (hU : IsOpen U) (hG : ContDiffOn ℝ ∞ G U)
    (hpos : ∀ x ∈ U, ∀ v ≠ 0, 0 < ⟪G x v,v⟫_ℝ)
    (hsym : ∀ x ∈ U, ∀ v w, ⟪G x v,w⟫_ℝ = ⟪G x w,v⟫_ℝ)
    {I O : Set ℝ} (hI : IsOpen I) (hIc : Convex ℝ I) (hO : IsOpen O)
    {s t : ℝ} (hs : s ∈ O) (h0 : (0 : ℝ) ∈ I) (ht : t ∈ I)
    (hq : ∀ r ∈ O, ∀ u ∈ I, ContDiffAt ℝ 2 q (r,u) ∧ q (r,u) ∈ U)
    (hode : ∀ r ∈ O, ∀ u ∈ I,
      HasDerivAt (rayVelocity q r)
        (-coordinateChristoffel (G (q (r,u))).inverse (fderiv ℝ G (q (r,u)))
          (rayVelocity q r u) (rayVelocity q r u)) u)
    {a : E} (ha : a ≠ 0)
    (hfoot : ∀ᶠ r in 𝓝 s, ⟪a,q (r,0)⟫_ℝ = 0)
    (hnormal : ∀ r ∈ O, rayVelocity q r 0 =
      movingMetricNormal (G (q (r,0))).inverse a) :
    rayGaussPair G q s t = 0 := by
  have hinv (r : ℝ) (hr : r ∈ O) :
      G (q (r,0)) ((G (q (r,0))).inverse a) = a :=
    metric_inverse_spec _ (hpos _ (hq r hr 0 h0).2) _
  have hinit : HasDerivAt (fun r ↦ raySpeedSq G q r 0) (2 * 0) s := by
    rw [mul_zero]
    apply (hasDerivAt_const s (1 : ℝ)).congr_of_eventuallyEq
    filter_upwards [hO.mem_nhds hs] with r hr
    exact (show raySpeedSq G q r 0 = 1 by
      rw [raySpeedSq, hnormal r hr]
      exact movingMetricNormal_unit _ _ _ (hinv r hr)
        (metric_inverse_pos _ (hpos _ (hq r hr 0 h0).2) ha))
  have hp := hasDerivAt_ray_variation ((hq s hs 0 h0).1.differentiableAt (by norm_num))
  have hz := moving_foot_constraint_derivative (hasDerivAt_const s a) hp hfoot
  have hpair := metric_gauss_family_from_initial_speed hU hG hpos hsym hI hIc hO
    hs h0 hq hode hinit ht
  have he : rayGaussPair G q s 0 = 0 := by
    unfold rayGaussPair
    rw [hnormal s hs, movingMetricNormal_pairing _ _ _ _ (hinv s hs), hz]
    simp
  simpa [he] using hpair

omit [CompleteSpace E] [FiniteDimensional ℝ E] in
/-- The covector formula uniquely determines its ambient footprint vector. -/
theorem angular_footprint_vector_of_pairing {B p : E} {c : ℝ}
    (hB : ∀ w : E, ⟪B,w⟫_ℝ = c * ⟪p,w⟫_ℝ) : B = c • p := by
  apply ext_inner_right ℝ
  intro w
  rw [real_inner_smul_left, hB]

omit [CompleteSpace E] [FiniteDimensional ℝ E] in
/-- A derivative bound on the error from the identity suffices for
injectivity of the footprint, including on a convex closed foot set. -/
theorem angular_footprint_injOn_of_derivative_error
    {S : Set E} (hS : Convex ℝ S) {c : E → ℝ} {k : ℝ} (hk : k < 1)
    (hDiff : ∀ p ∈ S, DifferentiableAt ℝ (fun x ↦ c x • x - x) p)
    (hBound : ∀ p ∈ S, ‖fderiv ℝ (fun x ↦ c x • x - x) p‖ ≤ k) :
    InjOn (fun x ↦ c x • x) S := by
  intro x hx y hy he
  change c x • x = c y • y at he
  have h := hS.norm_image_sub_le_of_norm_fderiv_le hDiff hBound hy hx
  change ‖(c x • x - x) - (c y • y - y)‖ ≤ k * ‖x-y‖ at h
  rw [he, show (c y • y - x) - (c y • y - y) = -(x-y) by abel, norm_neg] at h
  by_contra hne
  have hpos := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  exact (not_lt_of_ge h) (by simpa using mul_lt_mul_of_pos_right hk hpos)

end Falconer
