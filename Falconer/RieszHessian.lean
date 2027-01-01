import Falconer.FiberGradientJets
import Falconer.SegmentHessianTaylor
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.InnerProductSpace.Adjoint

open Set Filter
open scoped ContDiff RealInnerProductSpace Topology
namespace Falconer

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

noncomputable def rieszGradient (f : V → ℝ) (x : V) : V :=
  (InnerProductSpace.toDual ℝ V).symm (fderiv ℝ f x)

theorem hasFDerivAt_rieszGradient {f : V → ℝ} {x : V}
    (h : DifferentiableAt ℝ (fderiv ℝ f) x) :
    HasFDerivAt (rieszGradient f)
      ((InnerProductSpace.toDual ℝ V).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
        (fderiv ℝ (fderiv ℝ f) x)) x :=
  ((InnerProductSpace.toDual ℝ V).symm.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt).comp
    x h.hasFDerivAt

theorem inner_fderiv_rieszGradient {f : V → ℝ} {x : V}
    (h : DifferentiableAt ℝ (fderiv ℝ f) x) (u v : V) :
    ⟪fderiv ℝ (rieszGradient f) x u, v⟫ = fderiv ℝ (fderiv ℝ f) x u v := by
  rw [(hasFDerivAt_rieszGradient h).fderiv]
  exact InnerProductSpace.toDual_symm_apply

theorem adjoint_fderiv_rieszGradient {f : V → ℝ} {x : V}
    (h : ContDiffAt ℝ ∞ f x) :
    (fderiv ℝ (rieszGradient f) x).adjoint = fderiv ℝ (rieszGradient f) x := by
  have hd := (h.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
  ext u
  apply ext_inner_right ℝ
  intro v
  rw [ContinuousLinearMap.adjoint_inner_left, ← real_inner_comm u,
    inner_fderiv_rieszGradient hd, inner_fderiv_rieszGradient hd]
  exact h.isSymmSndFDerivAt (by
    simp only [minSmoothness_of_isRCLikeNormedField]
    exact WithTop.coe_le_coe.mpr le_top) v u

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]

theorem fderiv_fiberGradient_eq_fderiv_rieszGradient {F : P × V → ℝ}
    {U : Set (P × V)} (hU : IsOpen U) (hF : ContDiffOn ℝ ∞ F U)
    {p : P} {x : V} (hx : (p,x) ∈ U) :
    fderiv ℝ (fun v => fiberGradient F (p,v)) x =
      fderiv ℝ (rieszGradient (fun v => F (p,v))) x := by
  apply Filter.EventuallyEq.fderiv_eq
  have hcont : ContinuousAt (fun v : V => (p,v)) x :=
    continuous_const.prodMk continuous_id |>.continuousAt
  have hnear := hcont.eventually_mem (hU.mem_nhds hx)
  filter_upwards [hnear] with v hv
  exact fiberGradient_eq_slice (((hF (p,v) hv).contDiffAt (hU.mem_nhds hv)).differentiableAt (by simp))

theorem adjoint_fderiv_fiberGradient {F : P × V → ℝ}
    {U : Set (P × V)} (hU : IsOpen U) (hF : ContDiffOn ℝ ∞ F U)
    {p : P} {x : V} (hx : (p,x) ∈ U) :
    (fderiv ℝ (fun v => fiberGradient F (p,v)) x).adjoint =
      fderiv ℝ (fun v => fiberGradient F (p,v)) x := by
  rw [fderiv_fiberGradient_eq_fderiv_rieszGradient hU hF hx]
  exact adjoint_fderiv_rieszGradient
    (((hF (p,x) hx).contDiffAt (hU.mem_nhds hx)).comp x
      (contDiffAt_const.prodMk contDiffAt_id))


noncomputable def rieszOperator (B : V →L[ℝ] V →L[ℝ] ℝ) : V →L[ℝ] V :=
  (InnerProductSpace.toDual ℝ V).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp B

theorem inner_rieszOperator (B : V →L[ℝ] V →L[ℝ] ℝ) (u v : V) :
    ⟪rieszOperator B u, v⟫ = B u v :=
  InnerProductSpace.toDual_symm_apply

theorem fderiv_rieszGradient_eq_rieszOperator {f : V → ℝ} {x : V}
    (h : DifferentiableAt ℝ (fderiv ℝ f) x) :
    fderiv ℝ (rieszGradient f) x = rieszOperator (fderiv ℝ (fderiv ℝ f) x) :=
  (hasFDerivAt_rieszGradient h).fderiv

theorem contDiff_rieszOperator (n : WithTop ℕ∞) :
    ContDiff ℝ n (rieszOperator : (V →L[ℝ] V →L[ℝ] ℝ) → (V →L[ℝ] V)) := by
  let L := (InnerProductSpace.toDual ℝ V).symm.toContinuousLinearEquiv.toContinuousLinearMap
  let C : (V →L[ℝ] V →L[ℝ] ℝ) →L[ℝ] (V →L[ℝ] V) := ContinuousLinearMap.compL ℝ V (V →L[ℝ] ℝ) V L
  change ContDiff ℝ n (⇑C)
  exact ContinuousLinearMap.contDiff (𝕜 := ℝ) (E := V →L[ℝ] V →L[ℝ] ℝ) (F := V →L[ℝ] V) C


theorem adjoint_rieszOperator (B : V →L[ℝ] V →L[ℝ] ℝ)
    (hs : ∀ u v, B u v = B v u) : (rieszOperator B).adjoint = rieszOperator B := by
  ext u
  apply ext_inner_right ℝ
  intro v
  rw [ContinuousLinearMap.adjoint_inner_left, ← real_inner_comm u,
    inner_rieszOperator, inner_rieszOperator]
  exact hs v u

theorem riesz_averagedTaylor
    {f : V → ℝ} {D : V → V →L[ℝ] ℝ}
    {H : V → V →L[ℝ] V →L[ℝ] ℝ} (u : V)
    (hD : ∀ t ∈ Icc (0:ℝ) 1, HasFDerivAt f (D (t • u)) (t • u))
    (hH : ∀ t ∈ Icc (0:ℝ) 1, HasFDerivAt D (H (t • u)) (t • u))
    (hC : ContinuousOn (fun t : ℝ => H (t • u)) (Icc 0 1)) (hcrit : D 0 = 0) :
    f u = f 0 + 1 / 2 * ⟪rieszOperator (averagedSegmentHessian H u) u,u⟫ := by
  rw [inner_rieszOperator]
  have h := segment_hessian_taylor_eq_average u hD hH hC hcrit
  linarith

theorem adjoint_riesz_averagedHessian
    (H : V → V →L[ℝ] V →L[ℝ] ℝ) (u : V)
    (hC : ContinuousOn (fun t : ℝ => H (t • u)) (Icc 0 1))
    (hS : ∀ t ∈ Icc (0:ℝ) 1, ∀ v w, H (t • u) v w = H (t • u) w v) :
    (rieszOperator (averagedSegmentHessian H u)).adjoint =
      rieszOperator (averagedSegmentHessian H u) := by
  apply adjoint_rieszOperator
  intro v w
  exact averagedSegmentHessian_symmetric H u v w hC (fun t ht => hS t ht v w)

end Falconer
