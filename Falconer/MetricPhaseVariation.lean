import Falconer.MetricInverseTimeDerivative
import Falconer.CoordinateSprayFlow

/-! The moving-endpoint Gauss chain rule for the spatial and angular
directions simultaneously. -/
open Set Filter
open scoped InnerProductSpace ContDiff Topology
namespace Falconer

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E]

theorem metricPhase_deriv_of_ray_variation
    {G : E → E →L[ℝ] E} {U : Set E} (hU : IsOpen U) (hG : ContDiffOn ℝ ∞ G U)
    (hp : ∀ x ∈ U, ∀ v ≠ 0, 0 < ⟪G x v,v⟫_ℝ)
    (hsym : ∀ x ∈ U, ∀ v w, ⟪G x v,w⟫_ℝ = ⟪G x w,v⟫_ℝ)
    {I O : Set ℝ} (hI : IsOpen I) (hIc : Convex ℝ I) (hO : IsOpen O)
    {s : ℝ} (hs : s ∈ O) (h0 : (0:ℝ) ∈ I)
    {q V : ℝ × ℝ → E} {θ : ℝ → E} {dθ : E} {τ : ℝ → ℝ} {dτ : ℝ}
    (hθ : HasDerivAt θ dθ s) (hτ : HasDerivAt τ dτ s) (ht : τ s ∈ I)
    (hq : ∀ r ∈ O, ∀ t ∈ I, ContDiffAt ℝ 2 q (r,t))
    (hnormal : ∀ r ∈ O, V (r,0) = movingMetricNormal (G (q (r,0))).inverse (θ r))
    (hfoot : ∀ r ∈ O, ⟪θ r,q (r,0)⟫_ℝ = 0)
    (hflow : ∀ r ∈ O, ∀ t ∈ I, q (r,t) ∈ U ∧
      HasDerivAt (fun b ↦ q (r,b)) (V (r,t)) t ∧
      HasDerivAt (fun b ↦ V (r,b)) (-metricSprayCoefficient G (q (r,t)) (V (r,t)) (V (r,t))) t ∧
      ⟪G (q (r,t)) (V (r,t)), V (r,t)⟫_ℝ = 1)
    {dz : E} (hz : HasDerivAt (fun r ↦ q (r,τ r)) dz s) :
    dτ = ⟪G (q (s,τ s)) (V (s,τ s)),dz⟫_ℝ +
      (Real.sqrt ⟪θ s,(G (q (s,0))).inverse (θ s)⟫_ℝ)⁻¹ * ⟪q (s,0),dθ⟫_ℝ := by
  have hV (r : ℝ) (hr : r ∈ O) (t : ℝ) (he : t ∈ I) :
      V (r,t) = rayVelocity q r t := by
    exact ((hflow r hr t he).2.1.deriv.symm.trans
      (hasDerivAt_ray_time ((hq r hr t he).differentiableAt (by norm_num))).deriv)
  have hode (r : ℝ) (hr : r ∈ O) (t : ℝ) (he : t ∈ I) :
      HasDerivAt (rayVelocity q r)
        (-metricSprayCoefficient G (q (r,t)) (rayVelocity q r t) (rayVelocity q r t)) t := by
    rw [← hV r hr t he]
    apply (hflow r hr t he).2.2.1.congr_of_eventuallyEq
    filter_upwards [hI.mem_nhds he] with u hu
    exact (hV r hr u hu).symm
  have hunit (r : ℝ) (hr : r ∈ O) (t : ℝ) (he : t ∈ I) :
      raySpeedSq G q r t = 1 := by
    unfold raySpeedSq
    rw [← hV r hr t he]
    exact (hflow r hr t he).2.2.2
  have hinit : HasDerivAt (fun r ↦ raySpeedSq G q r 0) (2 * 0) s := by
    rw [mul_zero]
    exact (hasDerivAt_const s (1:ℝ)).congr_of_eventuallyEq
      ((show ∀ᶠ r in 𝓝 s, r ∈ O from hO.mem_nhds hs).mono fun r hr ↦ hunit r hr 0 h0)
  have hpair := metric_gauss_family_from_initial_speed hU hG hp hsym hI hIc hO
    hs h0 (fun r hr t he ↦ ⟨hq r hr t he,(hflow r hr t he).1⟩) hode hinit ht
  simp only [mul_zero,add_zero] at hpair
  have hF := hasDerivAt_ray_variation ((hq s hs 0 h0).differentiableAt (by norm_num))
  have hperp := moving_foot_constraint_derivative hθ hF
    ((show ∀ᶠ r in 𝓝 s, r ∈ O from hO.mem_nhds hs).mono fun r hr ↦ hfoot r hr)
  have hinv := metric_inverse_spec (G (q (s,0))) (hp _ (hflow s hs 0 h0).1) (θ s)
  have hinitial : rayGaussPair G q s 0 =
      -((Real.sqrt ⟪θ s,(G (q (s,0))).inverse (θ s)⟫_ℝ)⁻¹ * ⟪q (s,0),dθ⟫_ℝ) := by
    unfold rayGaussPair
    rw [← hV s hs 0 h0,hnormal s hs,movingMetricNormal_pairing _ _ _ _ hinv,hperp,
      real_inner_comm dθ (q (s,0)),mul_neg]
  have hd := hz.deriv.symm.trans
    (hasDerivAt_ray_at_moving_time hτ ((hq s hs _ ht).differentiableAt (by norm_num))).deriv
  rw [hd,hV s hs _ ht]
  rw [inner_add_right,real_inner_smul_right]
  change dτ = (rayGaussPair G q s (τ s) + dτ * raySpeedSq G q s (τ s)) + _
  rw [hpair,hinitial,hunit s hs _ ht,mul_one]
  ring

end Falconer
