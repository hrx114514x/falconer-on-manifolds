import Falconer.DividedDifference
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! Zoom one fixed smooth coordinate exponential to its flat model.
The function being zoomed and its velocity derivative are input data. -/
open scoped ContDiff
namespace Falconer
set_option linter.unusedSectionVars false

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [ProperSpace V]

/-- Freeze the rescaled base point while varying the velocity radius. -/
def expZoomRay (E : V × V → V) (p : V × (V × ℝ)) (r : ℝ) : V :=
  E (p.2.2 • p.1, r • p.2.1)

/-- The zoom of the exponential, defined at zero using a divided difference. -/
noncomputable def expZoom (E : V × V → V) (p : V × (V × ℝ)) : V :=
  p.1 + radialDividedDifference (fun q => deriv (expZoomRay E q)) p p.2.2

theorem contDiff_expZoomRay {E : V × V → V} (hE : ContDiff ℝ ∞ E) :
    ContDiff ℝ ∞ (Function.uncurry (expZoomRay E)) := by
  change ContDiff ℝ ∞ (E ∘ fun p : (V × (V × ℝ)) × ℝ =>
    (p.1.2.2 • p.1.1, p.2 • p.1.2.1))
  apply hE.comp
  have ha : ContDiff ℝ ∞ (fun p : (V × (V × ℝ)) × ℝ => p.1.2.2) :=
    contDiff_snd.comp (contDiff_snd.comp contDiff_fst)
  have hb : ContDiff ℝ ∞ (fun p : (V × (V × ℝ)) × ℝ => p.1.1) :=
    contDiff_fst.comp contDiff_fst
  have hc : ContDiff ℝ ∞ (fun p : (V × (V × ℝ)) × ℝ => p.1.2.1) :=
    contDiff_fst.comp (contDiff_snd.comp contDiff_fst)
  exact (ha.smul hb).prodMk (contDiff_snd.smul hc)

theorem contDiff_expZoom {E : V × V → V} (hE : ContDiff ℝ ∞ E) :
    ContDiff ℝ ∞ (expZoom E) := by
  have hd : ContDiff ℝ ∞ (Function.uncurry (fun q : V × (V × ℝ) => deriv (expZoomRay E q))) :=
    contDiff_deriv_radial (contDiff_expZoomRay hE)
  have hD := contDiff_radialDividedDifference hd
  apply contDiff_fst.add
  exact hD.comp (contDiff_id.prodMk (contDiff_snd.comp contDiff_snd))

/-- The smooth zoom scales back to the original coordinate map, including at
the zero scale where both sides vanish. -/
theorem smul_expZoom_eq {E : V × V → V} (hE : ContDiff ℝ ∞ E)
    (hzero : ∀ z, E (z, 0) = z) (z v : V) (ε : ℝ) :
    ε • expZoom E (z, v, ε) = E (ε • z, ε • v) := by
  let p : V × (V × ℝ) := (z, v, ε)
  have hR : ContDiff ℝ ∞ (expZoomRay E p) := (contDiff_expZoomRay hE).comp
    (contDiff_const.prodMk contDiff_id)
  have hC : Continuous (deriv (expZoomRay E p)) :=
    (contDiff_deriv_radial (contDiff_expZoomRay hE)).continuous.comp
      (continuous_const.prodMk continuous_id)
  have h := sub_eq_smul_radialDividedDifference (f := expZoomRay E)
    (g := fun q => deriv (expZoomRay E q)) p ε hC
    (fun t => ((contDiff_infty_iff_fderiv.mp hR).1 t).hasDerivAt)
  have hz : expZoomRay E p 0 = ε • z := by simp [expZoomRay, p, hzero]
  calc
    ε • expZoom E (z, v, ε) = ε • z +
        ε • radialDividedDifference (fun q => deriv (expZoomRay E q)) p ε := smul_add _ _ _
    _ = E (ε • z, ε • v) := by rw [← h, hz]; simp [expZoomRay, p]

/-- At zero scale the zoom is the flat map when the initial velocity jet
of the coordinate exponential is the identity. -/
theorem expZoom_zero {E : V × V → V} (z v : V)
    (hv : HasDerivAt (fun r : ℝ => E (0, r • v)) v 0) :
    expZoom E (z, v, 0) = z + v := by
  have he : expZoomRay E (z, v, 0) = (fun r : ℝ => E (0, r • v)) := by
    funext r
    simp [expZoomRay]
  simp [expZoom, he, hv.deriv]


open Set Metric

/-- Local uniform approximation in the parameter, on any compact fiber. -/
theorem compact_uniform_parameter_zero
    {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    {F : ℝ × X → Y} (hF : Continuous F) {K : Set X} (hK : IsCompact K)
    {η : ℝ} (hη : 0 < η) :
    ∃ δ > 0, ∀ e : ℝ, |e| < δ → ∀ x ∈ K, dist (F (e, x)) (F (0, x)) < η := by
  have hKC : IsCompact (Icc (-1 : ℝ) 1 ×ˢ K) := isCompact_Icc.prod hK
  obtain ⟨δ, hδ, h⟩ := Metric.uniformContinuousOn_iff.mp
    (hKC.uniformContinuousOn_of_continuous hF.continuousOn) η hη
  refine ⟨min δ 1, lt_min hδ zero_lt_one, ?_⟩
  intro e he x hx
  have he₁ : |e| < 1 := he.trans_le (min_le_right _ _)
  have h₁ : (e, x) ∈ Icc (-1 : ℝ) 1 ×ˢ K := ⟨abs_le.mp he₁.le, hx⟩
  have h₀ : ((0 : ℝ), x) ∈ Icc (-1 : ℝ) 1 ×ˢ K :=
    ⟨⟨by norm_num, zero_le_one⟩, hx⟩
  apply h (e, x) h₁ (0, x) h₀
  rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, Real.dist_eq, sub_zero]
  exact he.trans_le (min_le_left _ _)

/-- Joint smoothness implies compact-uniform first-derivative approximation
of the family to its zero-scale map. -/
theorem compact_uniform_fderiv_parameter_zero
    {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {F : ℝ × X → Y} (hF : ContDiff ℝ ∞ F) {K : Set X} (hK : IsCompact K)
    {η : ℝ} (hη : 0 < η) :
    ∃ δ > 0, ∀ e : ℝ, |e| < δ → ∀ x ∈ K,
      dist (fderiv ℝ (fun y => F (e, y)) x) (fderiv ℝ (fun y => F (0, y)) x) < η := by
  let D : ((ℝ × X) →L[ℝ] Y) →L[ℝ] (X →L[ℝ] Y) :=
    (ContinuousLinearMap.compL ℝ X (ℝ × X) Y).flip (ContinuousLinearMap.inr ℝ ℝ X)
  have hd : Continuous (fun p => D (fderiv ℝ F p)) :=
    D.continuous.comp ((contDiff_infty_iff_fderiv.mp hF).2.continuous)
  have hEq (e : ℝ) (x : X) : fderiv ℝ (fun y => F (e, y)) x = D (fderiv ℝ F (e, x)) := by
    have hi : HasFDerivAt (fun y : X => (e, y)) (ContinuousLinearMap.inr ℝ ℝ X) x :=
      hasFDerivAt_prodMk_right e x
    exact (((contDiff_infty_iff_fderiv.mp hF).1 (e, x)).hasFDerivAt.comp x hi).fderiv
  simp_rw [hEq]
  exact compact_uniform_parameter_zero hd hK hη


/-- A jointly smooth family converges to its zero-scale map in each fiberwise
derivative order, uniformly on every compact set of fiber variables. -/
theorem compact_uniform_iteratedFDeriv_parameter_zero
    {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {F : ℝ × X → Y} (hF : ContDiff ℝ ∞ F) (k : ℕ) {K : Set X} (hK : IsCompact K)
    {η : ℝ} (hη : 0 < η) :
    ∃ δ > 0, ∀ e : ℝ, |e| < δ → ∀ x ∈ K,
      dist (iteratedFDeriv ℝ k (fun y => F (e, y)) x)
        (iteratedFDeriv ℝ k (fun y => F (0, y)) x) < η := by
  let J := ContinuousLinearMap.inr ℝ ℝ X
  let D : (ContinuousMultilinearMap ℝ (fun _ : Fin k => ℝ × X) Y) →L[ℝ]
      ContinuousMultilinearMap ℝ (fun _ : Fin k => X) Y :=
    ContinuousMultilinearMap.compContinuousLinearMapL (fun _ => J)
  have hd : Continuous (fun p => D (iteratedFDeriv ℝ k F p)) :=
    D.continuous.comp (hF.continuous_iteratedFDeriv
      (WithTop.coe_le_coe.mpr (show (k : ℕ∞) ≤ ⊤ from le_top)))
  have hEq (e : ℝ) (x : X) : iteratedFDeriv ℝ k (fun y => F (e, y)) x =
      D (iteratedFDeriv ℝ k F (e, x)) := by
    let G (p : ℝ × X) := F ((e, 0) + p)
    have hG : ContDiff ℝ k G := (contDiff_infty.mp hF k).comp
      (contDiff_const.add contDiff_id)
    have he : (fun y => F (e, y)) = G ∘ J := by
      funext y
      simp [G, J, Function.comp_def]
    rw [he, J.iteratedFDeriv_comp_right hG x le_rfl]
    dsimp only [G, D, ContinuousMultilinearMap.compContinuousLinearMapL_apply]
    rw [iteratedFDeriv_comp_add_left]
    simp [J]
  simp_rw [hEq]
  exact compact_uniform_parameter_zero hd hK hη


/-- On fixed compact coordinate sets the smooth zoom converges in each
fiberwise derivative order to the flat addition model. -/
theorem compact_uniform_expZoom_flat
    {E : V × V → V} (hE : ContDiff ℝ ∞ E)
    (hvel : ∀ v, HasDerivAt (fun r : ℝ => E (0, r • v)) v 0)
    (k : ℕ) {K : Set (V × V)} (hK : IsCompact K) {η : ℝ} (hη : 0 < η) :
    ∃ δ > 0, ∀ e : ℝ, |e| < δ → ∀ p ∈ K,
      dist (iteratedFDeriv ℝ k (fun y : V × V => expZoom E (y.1, y.2, e)) p)
        (iteratedFDeriv ℝ k (fun y : V × V => y.1 + y.2) p) < η := by
  let F (p : ℝ × (V × V)) := expZoom E (p.2.1, p.2.2, p.1)
  have hs : ContDiff ℝ ∞ F := (contDiff_expZoom hE).comp
    ((contDiff_fst.comp contDiff_snd).prodMk
      ((contDiff_snd.comp contDiff_snd).prodMk contDiff_fst))
  have h0 : (fun y : V × V => F (0, y)) = fun y => y.1 + y.2 := by
    funext y
    exact expZoom_zero y.1 y.2 (hvel y.2)
  obtain ⟨δ, hδ, h⟩ := compact_uniform_iteratedFDeriv_parameter_zero hs k hK hη
  refine ⟨δ, hδ, fun e he p hp => ?_⟩
  simpa only [h0] using h e he p hp

end Falconer
