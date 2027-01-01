import Falconer.ExponentialZoom
import Falconer.QuantitativeChart

/-! Zoomed normal-ray charts from a smoothly varying choice of foot and normal. -/

open scoped ContDiff NNReal
open Set Metric

namespace Falconer

variable {P A V : Type}
variable [NormedAddCommGroup P] [NormedSpace ℝ P]
variable [NormedAddCommGroup A] [NormedSpace ℝ A]
variable [NormedAddCommGroup V] [NormedSpace ℝ V] [ProperSpace V]

/-- Work with the fixed geometry before scaling. The normal is evaluated at
the scaled foot, while the exponential zoom takes the unscaled foot. -/
noncomputable def normalZoom (E : V × V → V) (foot : P × A → V)
    (normal : P × V → V) (q : ℝ × (P × (A × ℝ))) : V :=
  let z := foot (q.2.1, q.2.2.1)
  expZoom E (z, q.2.2.2 • normal (q.2.1, q.1 • z), q.1)

theorem contDiff_normalZoom {E : V × V → V} {foot : P × A → V}
    {normal : P × V → V} (hE : ContDiff ℝ ∞ E) (hfoot : ContDiff ℝ ∞ foot)
    (hnormal : ContDiff ℝ ∞ normal) :
    ContDiff ℝ ∞ (normalZoom E foot normal) := by
  let Q := ℝ × (P × (A × ℝ))
  have hθ : ContDiff ℝ ∞ (fun q : Q => q.2.1) := contDiff_fst.comp contDiff_snd
  have ha : ContDiff ℝ ∞ (fun q : Q => q.2.2.1) :=
    contDiff_fst.comp (contDiff_snd.comp contDiff_snd)
  have ht : ContDiff ℝ ∞ (fun q : Q => q.2.2.2) :=
    contDiff_snd.comp (contDiff_snd.comp contDiff_snd)
  have hz := hfoot.comp (hθ.prodMk ha)
  have hn := hnormal.comp (hθ.prodMk (contDiff_fst.smul hz))
  exact (contDiff_expZoom hE).comp (hz.prodMk ((ht.smul hn).prodMk contDiff_fst))

omit [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup A] [NormedSpace ℝ A] in
theorem normalZoom_at_zero {E : V × V → V} (foot : P × A → V)
    (normal : P × V → V) (θ : P) (a : A) (t : ℝ)
    (hE : ∀ v : V, HasDerivAt (fun r : ℝ => E (0, r • v)) v 0) :
    normalZoom E foot normal (0, θ, a, t) = foot (θ, a) + t • normal (θ, 0) := by
  simpa only [normalZoom, zero_smul] using
    expZoom_zero (foot (θ, a)) (t • normal (θ, 0)) (hE _)

omit [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup A] [NormedSpace ℝ A] in
theorem smul_normalZoom_eq {E : V × V → V} (foot : P × A → V)
    (normal : P × V → V) (hE : ContDiff ℝ ∞ E) (hzero : ∀ z, E (z, 0) = z)
    (ε : ℝ) (θ : P) (a : A) (t : ℝ) :
    ε • normalZoom E foot normal (ε, θ, a, t) =
      E (ε • foot (θ, a), (ε * t) • normal (θ, ε • foot (θ, a))) := by
  simpa only [normalZoom, smul_smul] using
    smul_expZoom_eq hE hzero (foot (θ, a)) (t • normal (θ, ε • foot (θ, a))) ε

/-- On compact angle/foot/time sets the derivative in foot and time tends
uniformly to the corresponding flat linear chart. -/
theorem normalZoom_uniform_fiber_fderiv
    {E : V × V → V} {foot : P × A → V} {normal : P × V → V}
    (hE : ContDiff ℝ ∞ E) (hfoot : ContDiff ℝ ∞ foot) (hnormal : ContDiff ℝ ∞ normal)
    (hvel : ∀ v : V, HasDerivAt (fun r : ℝ => E (0, r • v)) v 0)
    (L : P → ((A × ℝ) →L[ℝ] V))
    (hflat : ∀ θ a t, foot (θ, a) + t • normal (θ, 0) = L θ (a,t))
    {K : Set (P × (A × ℝ))} (hK : IsCompact K) {η : ℝ} (hη : 0 < η) :
    ∃ δ > 0, ∀ ε : ℝ, |ε| < δ → ∀ q ∈ K,
      ‖fderiv ℝ (fun x : A × ℝ => normalZoom E foot normal (ε,q.1,x)) q.2 - L q.1‖ < η := by
  let Q := ℝ × (P × (A × ℝ))
  let J : (A × ℝ) →L[ℝ] Q :=
    (ContinuousLinearMap.inr ℝ ℝ (P × (A × ℝ))).comp (ContinuousLinearMap.inr ℝ P (A × ℝ))
  let R : (Q →L[ℝ] V) →L[ℝ] ((A × ℝ) →L[ℝ] V) :=
    (ContinuousLinearMap.compL ℝ (A × ℝ) Q V).flip J
  have hZ := contDiff_normalZoom hE hfoot hnormal
  have hC : Continuous (fun q : Q => R (fderiv ℝ (normalZoom E foot normal) q)) :=
    R.continuous.comp ((contDiff_infty_iff_fderiv.mp hZ).2.continuous)
  have hD (ε : ℝ) (q : P × (A × ℝ)) :
      fderiv ℝ (fun x : A × ℝ => normalZoom E foot normal (ε,q.1,x)) q.2 =
      R (fderiv ℝ (normalZoom E foot normal) (ε,q)) := by
    have hj : HasFDerivAt (fun x : A × ℝ => (ε,q.1,x)) J q.2 :=
      (hasFDerivAt_prodMk_right ε q).comp q.2 (hasFDerivAt_prodMk_right q.1 q.2)
    exact (((contDiff_infty_iff_fderiv.mp hZ).1 (ε,q)).hasFDerivAt.comp q.2 hj).fderiv
  obtain ⟨δ, hδ, h⟩ := compact_uniform_parameter_zero hC hK hη
  refine ⟨δ, hδ, fun ε hε q hq => ?_⟩
  have hlim : (fun x : A × ℝ => normalZoom E foot normal (0,q.1,x)) = L q.1 := by
    funext x
    exact (normalZoom_at_zero foot normal q.1 x.1 x.2 hvel).trans (hflat q.1 x.1 x.2)
  simpa only [dist_eq_norm, ← hD, hlim, ContinuousLinearMap.fderiv] using h ε hε q hq

/-- A single spatial ball is covered uniquely at every sufficiently small
scale and every angle in the compact parameter set. -/
theorem normalZoom_common_image
    [ProperSpace A] {E : V × V → V} {foot : P × A → V} {normal : P × V → V}
    (hE : ContDiff ℝ ∞ E) (hfoot : ContDiff ℝ ∞ foot) (hnormal : ContDiff ℝ ∞ normal)
    (hvel : ∀ v : V, HasDerivAt (fun r : ℝ => E (0, r • v)) v 0)
    (L : P → ((A × ℝ) ≃L[ℝ] V))
    (hflat : ∀ θ a t, foot (θ, a) + t • normal (θ, 0) = L θ (a,t))
    (hzero : ∀ θ, foot (θ,0) = 0)
    {K : Set P} (hK : IsCompact K) {R ρ : ℝ} (hR : 0 ≤ R)
    (c : ℝ≥0) (hc : 0 < c)
    (hsmall : ∀ θ ∈ K, c < ‖((L θ).symm : V →L[ℝ] A × ℝ)‖₊⁻¹)
    (hρ : ∀ θ ∈ K, ρ ≤ (((‖((L θ).symm : V →L[ℝ] A × ℝ)‖₊ : ℝ)⁻¹ - c) * R)) :
    ∃ δ > 0, ∀ ε : ℝ, |ε| < δ → ∀ θ ∈ K, ∀ z ∈ closedBall (0 : V) ρ,
      ∃! x, x ∈ closedBall (0 : A × ℝ) R ∧ normalZoom E foot normal (ε, θ, x) = z := by
  obtain ⟨δ, hδ, h⟩ := normalZoom_uniform_fiber_fderiv hE hfoot hnormal hvel
    (fun θ => (L θ : (A × ℝ) →L[ℝ] V)) hflat (hK.prod (isCompact_closedBall (0 : A × ℝ) R))
    (show 0 < (c : ℝ) from hc)
  refine ⟨δ, hδ, fun ε hε θ hθ z hz => ?_⟩
  let f : Unit → A × ℝ → V := fun _ x => normalZoom E foot normal (ε, θ, x)
  have hf : ContDiff ℝ ∞ (f ()) :=
    (contDiff_normalZoom hE hfoot hnormal).comp
      (contDiff_const.prodMk (contDiff_const.prodMk contDiff_id))
  have hcenter (p : Unit) : f p 0 = 0 := by
    have he : expZoomRay E (0,0,ε) = (fun _ => E (0,0)) := by
      funext r
      simp [expZoomRay]
    simp [f, normalZoom, hzero, expZoom, he, radialDividedDifference]
  exact family_chart_unique_preimage f (L θ) (convex_closedBall _ _) hR Subset.rfl
    (fun p x _ => by cases p; exact (contDiff_infty_iff_fderiv.mp hf).1 x)
    (fun _ x hx => (h ε hε (θ,x) ⟨hθ,hx⟩).le) (hsmall θ hθ) hcenter ()
    (closedBall_subset_closedBall (hρ θ hθ) hz)

end Falconer
