import Falconer.CoordinateGauss
import Falconer.GaussMixedPartial
import Mathlib.Analysis.Calculus.MeanValue

/-! The scalar identity for a jointly smooth family, and its signed-time
integration. Variation is the first coordinate and travel time the second. -/
open Set Filter
open scoped InnerProductSpace ContDiff Topology
namespace Falconer

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

noncomputable def rayVelocity (q : ℝ × ℝ → E) (s t : ℝ) : E :=
  fderiv ℝ q (s,t) (0,1)

noncomputable def rayVariation (q : ℝ × ℝ → E) (s t : ℝ) : E :=
  fderiv ℝ q (s,t) (1,0)

theorem hasDerivAt_ray_time {q : ℝ × ℝ → E} {s t : ℝ}
    (hq : DifferentiableAt ℝ q (s,t)) :
    HasDerivAt (fun r : ℝ ↦ q (s,r)) (rayVelocity q s t) t := by
  exact hq.hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_const t s).prodMk (hasDerivAt_id t))

theorem hasDerivAt_ray_variation {q : ℝ × ℝ → E} {s t : ℝ}
    (hq : DifferentiableAt ℝ q (s,t)) :
    HasDerivAt (fun r : ℝ ↦ q (r,t)) (rayVariation q s t) s := by
  exact hq.hasFDerivAt.comp_hasDerivAt s ((hasDerivAt_id s).prodMk (hasDerivAt_const s t))

noncomputable def raySpeedSq (G : E → E →L[ℝ] E) (q : ℝ × ℝ → E) (s t : ℝ) : ℝ :=
  ⟪G (q (s,t)) (rayVelocity q s t), rayVelocity q s t⟫_ℝ

noncomputable def rayGaussPair (G : E → E →L[ℝ] E) (q : ℝ × ℝ → E) (s t : ℝ) : ℝ :=
  ⟪G (q (s,t)) (rayVelocity q s t), rayVariation q s t⟫_ℝ

theorem hasDerivAt_gaussFamily
    {G : E → E →L[ℝ] E} {q : ℝ × ℝ → E} {s t : ℝ} {A Γ : E →L[ℝ] E →L[ℝ] E}
    (hq : ContDiffAt ℝ 2 q (s,t))
    (hG : HasFDerivAt G A (q (s,t)))
    (hode : HasDerivAt (rayVelocity q s) (-Γ (rayVelocity q s t) (rayVelocity q s t)) t)
    (hsym : ∀ v w, ⟪G (q (s,t)) v,w⟫_ℝ = ⟪G (q (s,t)) w,v⟫_ℝ)
    (hK : DiagonalKoszul (G (q (s,t))) A Γ) :
    HasDerivAt (rayGaussPair G q s)
      ((1/2 : ℝ) * deriv (fun r ↦ raySpeedSq G q r t) s) t := by
  obtain ⟨M, hTs, hJt⟩ := hasDerivAt_mixed_partials_pair hq
  have hd := hq.differentiableAt (by norm_num)
  exact hasDerivAt_coordinate_gauss rfl rfl hG (hasDerivAt_ray_time hd)
    (hasDerivAt_ray_variation hd) hode hTs hJt hsym hK

/-- Constant derivative over any open interval, without a time-sign
restriction. This supplies both the normal and radial Gauss consequences. -/
theorem gauss_eq_affine_of_hasDerivAt_const {I : Set ℝ} (hi : IsOpen I) (hc : Convex ℝ I)
    {f : ℝ → ℝ} (a : ℝ) (hf : ∀ t ∈ I, HasDerivAt f a t) {s : ℝ} (hs : s ∈ I) :
    EqOn f (fun t ↦ f s + (t-s) * a) I := by
  have hg (t : ℝ) : HasDerivAt (fun t ↦ f s + (t-s) * a) a t := by
    simpa using ((((hasDerivAt_id t).sub_const s).mul_const a).const_add (f s))
  exact hi.eqOn_of_deriv_eq hc.isPreconnected
    (fun u hu ↦ (hf u hu).differentiableAt.differentiableWithinAt)
    (fun u _ ↦ (hg u).differentiableAt.differentiableWithinAt)
    (fun u hu ↦ (hf u hu).deriv.trans (hg u).deriv.symm) hs (by simp)

/-- One integration formula covers normal variations (a = 0, initial
pairing possibly nonzero) and radial variations (initial pairing zero). -/
theorem gaussFamily_signed_transport {I : Set ℝ} (hi : IsOpen I) (hc : Convex ℝ I)
    {G : E → E →L[ℝ] E} {q : ℝ × ℝ → E} {s a t₀ : ℝ} (ht₀ : t₀ ∈ I)
    (hgauss : ∀ t ∈ I, HasDerivAt (rayGaussPair G q s)
      ((1/2 : ℝ) * deriv (fun r ↦ raySpeedSq G q r t) s) t)
    (hspeed : ∀ t ∈ I, deriv (fun r ↦ raySpeedSq G q r t) s = 2*a) :
    EqOn (rayGaussPair G q s) (fun t ↦ rayGaussPair G q s t₀ + (t-t₀)*a) I := by
  apply gauss_eq_affine_of_hasDerivAt_const hi hc a _ ht₀
  intro t ht
  have h := hgauss t ht
  rw [hspeed t ht, show (1/2 : ℝ) * (2*a) = a by ring] at h
  exact h

theorem raySpeedSq_eq_initial_of_spray
    {I : Set ℝ} (hi : IsOpen I) (hc : Convex ℝ I)
    {G : E → E →L[ℝ] E} {q : ℝ × ℝ → E} {s t₀ : ℝ} (ht₀ : t₀ ∈ I)
    (h : ∀ t ∈ I, ∃ A Γ : E →L[ℝ] E →L[ℝ] E,
      DifferentiableAt ℝ q (s,t) ∧ HasFDerivAt G A (q (s,t)) ∧
      HasDerivAt (rayVelocity q s) (-Γ (rayVelocity q s t) (rayVelocity q s t)) t ∧
      (∀ v w, ⟪G (q (s,t)) v,w⟫_ℝ = ⟪G (q (s,t)) w,v⟫_ℝ) ∧
      DiagonalKoszul (G (q (s,t))) A Γ) :
    EqOn (raySpeedSq G q s) (fun _ ↦ raySpeedSq G q s t₀) I := by
  have hz : ∀ t ∈ I, HasDerivAt (raySpeedSq G q s) 0 t := by
    intro t ht
    obtain ⟨A,Γ,hq,hG,hode,hsym,hk⟩ := h t ht
    exact hasDerivAt_metric_speed_zero hG (hasDerivAt_ray_time hq) hode hsym hk
  simpa using gauss_eq_affine_of_hasDerivAt_const hi hc 0 hz ht₀

/-- In a smooth family with conserved speed, take the variation derivative
at initial time. Unit normal rays have constant initial energy; varying the
initial velocity of radial rays instead gives half its derivative. -/
theorem gaussFamily_from_initial_speed
    {I : Set ℝ} (hi : IsOpen I) (hc : Convex ℝ I)
    {G : E → E →L[ℝ] E} {q : ℝ × ℝ → E} {s t₀ a : ℝ} (ht₀ : t₀ ∈ I)
    (hgauss : ∀ t ∈ I, HasDerivAt (rayGaussPair G q s)
      ((1/2 : ℝ) * deriv (fun r ↦ raySpeedSq G q r t) s) t)
    (hconserve : ∀ᶠ r in 𝓝 s, ∀ t ∈ I, raySpeedSq G q r t = raySpeedSq G q r t₀)
    (hinit : HasDerivAt (fun r ↦ raySpeedSq G q r t₀) (2*a) s) :
    EqOn (rayGaussPair G q s) (fun t ↦ rayGaussPair G q s t₀ + (t-t₀)*a) I := by
  apply gaussFamily_signed_transport hi hc ht₀ hgauss
  intro t ht
  exact (hinit.congr_of_eventuallyEq (hconserve.mono fun r hr ↦ hr t ht)).deriv

theorem gaussFamily_normal_transport
    {I : Set ℝ} (hi : IsOpen I) (hc : Convex ℝ I)
    {G : E → E →L[ℝ] E} {q : ℝ × ℝ → E} {s t₀ : ℝ} (ht₀ : t₀ ∈ I)
    (hgauss : ∀ t ∈ I, HasDerivAt (rayGaussPair G q s)
      ((1/2 : ℝ) * deriv (fun r ↦ raySpeedSq G q r t) s) t)
    (hconserve : ∀ᶠ r in 𝓝 s, ∀ t ∈ I, raySpeedSq G q r t = raySpeedSq G q r t₀)
    (hunit : ∀ᶠ r in 𝓝 s, raySpeedSq G q r t₀ = 1) :
    EqOn (rayGaussPair G q s) (fun _ ↦ rayGaussPair G q s t₀) I := by
  have hzero : HasDerivAt (fun r ↦ raySpeedSq G q r t₀) (2*(0:ℝ)) s := by
    simpa using (hasDerivAt_const s (1 : ℝ)).congr_of_eventuallyEq hunit
  simpa using gaussFamily_from_initial_speed hi hc ht₀ hgauss hconserve hzero

/-- At a fixed base, the derivative of initial speed for the radial
velocity variation v + r w has exactly the factor two. -/
theorem hasDerivAt_raySpeedSq_radial_init
    {G : E → E →L[ℝ] E} {q : ℝ × ℝ → E} {x v w : E}
    (hpos : ∀ᶠ r in 𝓝 (0 : ℝ), q (r,0) = x)
    (hvel : ∀ᶠ r in 𝓝 (0 : ℝ), rayVelocity q r 0 = v + r • w)
    (hsym : ∀ u z, ⟪G x u,z⟫_ℝ = ⟪G x z,u⟫_ℝ) :
    HasDerivAt (fun r ↦ raySpeedSq G q r 0) (2 * ⟪G x v,w⟫_ℝ) 0 := by
  have hv : HasDerivAt (fun r : ℝ ↦ v + r • w) w 0 := by
    simpa using ((hasDerivAt_id (0:ℝ)).smul_const w).const_add v
  have H := ((G x).hasFDerivAt.comp_hasDerivAt (0:ℝ) hv).inner ℝ hv
  have HD : HasDerivAt (fun r : ℝ ↦ ⟪G x (v + r • w),v + r • w⟫_ℝ)
      (2 * ⟪G x v,w⟫_ℝ) 0 := by
    simpa [Function.comp_def, hsym w v, two_mul] using H
  apply HD.congr_of_eventuallyEq
  filter_upwards [hpos,hvel] with r hr hv'
  simp [raySpeedSq, hr,hv']

theorem gaussFamily_radial_transport
    {I : Set ℝ} (hi : IsOpen I) (hc : Convex ℝ I)
    {G : E → E →L[ℝ] E} {q : ℝ × ℝ → E} {x v w : E} (h₀ : (0 : ℝ) ∈ I)
    (hd : DifferentiableAt ℝ q (0,0))
    (hgauss : ∀ t ∈ I, HasDerivAt (rayGaussPair G q 0)
      ((1/2 : ℝ) * deriv (fun r ↦ raySpeedSq G q r t) 0) t)
    (hconserve : ∀ᶠ r in 𝓝 (0 : ℝ), ∀ t ∈ I, raySpeedSq G q r t = raySpeedSq G q r 0)
    (hpos : ∀ᶠ r in 𝓝 (0 : ℝ), q (r,0) = x)
    (hvel : ∀ᶠ r in 𝓝 (0 : ℝ), rayVelocity q r 0 = v + r • w)
    (hsym : ∀ u z, ⟪G x u,z⟫_ℝ = ⟪G x z,u⟫_ℝ) :
    EqOn (rayGaussPair G q 0) (fun t ↦ t * ⟪G x v,w⟫_ℝ) I := by
  have hq0 := (hasDerivAt_const (0:ℝ) x).congr_of_eventuallyEq hpos
  have hv0 : rayVariation q 0 0 = 0 :=
    (hasDerivAt_ray_variation hd).deriv.symm.trans hq0.deriv
  have hpair : rayGaussPair G q 0 0 = 0 := by simp [rayGaussPair,hv0]
  simpa [hpair] using gaussFamily_from_initial_speed hi hc h₀ hgauss hconserve
    (hasDerivAt_raySpeedSq_radial_init hpos hvel hsym)

end Falconer
