import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! Same-parent angular jet bounds in one fixed gnomonic cap coordinate
system. Spatial and angular mean-value bounds apply in different variables;
the second keeps the same-parent separation rather than losing it. -/
open Set

namespace Falconer

variable {X A F : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The difference of angular jets at one angle costs the separation of the
two spatial points, with no differentiation of spatial measures or weights. -/
theorem capMixed_jet_difference_le (G : X → A → F) (j : ℕ)
    {U : Set X} (hU : Convex ℝ U) (θ : A) {C : ℝ}
    (hd : ∀ z ∈ U, DifferentiableAt ℝ (fun x => iteratedFDeriv ℝ j (G x) θ) z)
    (hD : ∀ z ∈ U, ‖fderiv ℝ (fun x => iteratedFDeriv ℝ j (G x) θ) z‖ ≤ C)
    {x y : X} (hx : x ∈ U) (hy : y ∈ U) :
    ‖iteratedFDeriv ℝ j (G x) θ - iteratedFDeriv ℝ j (G y) θ‖ ≤ C * ‖x-y‖ :=
  hU.norm_image_sub_le_of_norm_fderiv_le hd hD hy hx

/-- Angular drift of the jet difference is Lipschitz at the scale of the
spatial separation. The hypothesis is a spatial derivative bound for the
next angular jet, uniform over the enlarged convex cap box. -/
theorem capMixed_jet_drift_le (G : X → A → F) (j : ℕ)
    {U : Set X} (hU : Convex ℝ U) {W : Set A} (hW : Convex ℝ W)
    {C : ℝ}
    (hd : ∀ θ ∈ W, ∀ z ∈ U,
      DifferentiableAt ℝ (fun x => iteratedFDeriv ℝ (j+1) (G x) θ) z)
    (hD : ∀ θ ∈ W, ∀ z ∈ U,
      ‖fderiv ℝ (fun x => iteratedFDeriv ℝ (j+1) (G x) θ) z‖ ≤ C)
    {x y : X} (hx : x ∈ U) (hy : y ∈ U)
    (hAx : Differentiable ℝ (iteratedFDeriv ℝ j (G x)))
    (hAy : Differentiable ℝ (iteratedFDeriv ℝ j (G y)))
    {θ θ₀ : A} (hθ : θ ∈ W) (h₀ : θ₀ ∈ W) :
    ‖(iteratedFDeriv ℝ j (G x) θ - iteratedFDeriv ℝ j (G y) θ) -
      (iteratedFDeriv ℝ j (G x) θ₀ - iteratedFDeriv ℝ j (G y) θ₀)‖
     ≤ C * ‖x-y‖ * ‖θ-θ₀‖ := by
  apply hW.norm_image_sub_le_of_norm_fderiv_le
    (fun a _ => (hAx a).sub (hAy a)) ?_ h₀ hθ
  intro a ha
  rw [fderiv_sub (hAx a) (hAy a)]
  have hb := capMixed_jet_difference_le G (j+1) hU a (hd a ha) (hD a ha) hx hy
  rw [iteratedFDeriv_succ_eq_comp_left, iteratedFDeriv_succ_eq_comp_left,
    Function.comp_apply, Function.comp_apply, ← LinearIsometryEquiv.map_sub,
    LinearIsometryEquiv.norm_map] at hb
  exact hb

/-- A jointly smooth phase gives a jointly differentiable angular jet,
by restriction of the full jet to the fixed angular inclusion. -/
theorem capMixed_differentiable_angularJet (G : X → A → F) (j : ℕ)
    (hG : ContDiff ℝ (j+1 : ℕ) (Function.uncurry G)) :
    Differentiable ℝ (fun p : X × A => iteratedFDeriv ℝ j (G p.1) p.2) := by
  let L := ContinuousLinearMap.inr ℝ X A
  let R : (ContinuousMultilinearMap ℝ (fun _ : Fin j => X × A) F) →L[ℝ]
      ContinuousMultilinearMap ℝ (fun _ : Fin j => A) F :=
    ContinuousMultilinearMap.compContinuousLinearMapL (fun _ => L)
  have heq (p : X × A) : iteratedFDeriv ℝ j (G p.1) p.2 =
      R (iteratedFDeriv ℝ j (Function.uncurry G) p) := by
    let f (z : X × A) := Function.uncurry G ((p.1,0) + z)
    have hf : ContDiff ℝ j f :=
      (hG.of_le (by exact_mod_cast Nat.le_succ j)).comp (contDiff_const.add contDiff_id)
    have h : G p.1 = f ∘ L := by funext a; simp [f, L, Function.comp_def]
    rw [h, L.iteratedFDeriv_comp_right hf p.2 le_rfl]
    change (iteratedFDeriv ℝ j ((Function.uncurry G) ∘ (fun z : X × A => (p.1,0) + z))
      (L p.2)).compContinuousLinearMap (fun _ => L) = _
    dsimp only [Function.comp_def]
    rw [iteratedFDeriv_comp_add_left]
    simp [R, ContinuousMultilinearMap.compContinuousLinearMapL_apply, L, Prod.mk_add_mk]
  simp_rw [heq]
  exact R.differentiable.comp (hG.differentiable_iteratedFDeriv (by exact_mod_cast Nat.lt_succ_self j))

end Falconer
