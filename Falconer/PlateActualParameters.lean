import Mathlib.Analysis.InnerProductSpace.Projection
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Trace
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.MeasureTheory.Measure.MeasureSpace
import Mathlib.Tactic

/-! Compact actual orthogonal-projection parameters and the exact
radial zero plate as a smooth local Exp image. -/
namespace Falconer
noncomputable section
open Set MeasureTheory Filter
open scoped InnerProductSpace ContDiff Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

def plateOrthogonalParameter (k : ℕ) : Set (E →L[ℝ] E) :=
  {P | ‖P‖ ≤ 1 ∧ (∀ v, P (P v) = P v) ∧
    (∀ v w, ⟪P v,w⟫_ℝ = ⟪v,P w⟫_ℝ) ∧
    LinearMap.trace ℝ E P.toLinearMap = (k:ℝ)}

theorem plateOrthogonalParameter_closed (k : ℕ) :
    IsClosed (plateOrthogonalParameter (E:=E) k) := by
  unfold plateOrthogonalParameter
  refine (isClosed_le continuous_norm continuous_const).inter ?_
  refine IsClosed.inter ?_ (IsClosed.inter ?_ ?_)
  · change IsClosed {P : E →L[ℝ] E | ∀ v, P (P v) = P v}
    rw [show {P : E →L[ℝ] E | ∀ v, P (P v) = P v} = ⋂ v : E, {P : E →L[ℝ] E | P (P v) = P v} by ext; simp]
    exact isClosed_iInter fun v => isClosed_eq (by fun_prop) (by fun_prop)
  · change IsClosed {P : E →L[ℝ] E | ∀ v w, ⟪P v,w⟫_ℝ = ⟪v,P w⟫_ℝ}
    rw [show {P : E →L[ℝ] E | ∀ v w, ⟪P v,w⟫_ℝ = ⟪v,P w⟫_ℝ} = ⋂ v : E, ⋂ w : E, {P : E →L[ℝ] E | ⟪P v,w⟫_ℝ = ⟪v,P w⟫_ℝ} by ext; simp]
    exact isClosed_iInter fun v => isClosed_iInter fun w =>
      isClosed_eq (by fun_prop) (by fun_prop)
  · let f : (E →L[ℝ] E) →ₗ[ℝ] ℝ :=
      (LinearMap.trace ℝ E).comp (ContinuousLinearMap.coeLM ℝ)
    exact isClosed_eq f.continuous_of_finiteDimensional continuous_const

theorem plateOrthogonalParameter_compact (k : ℕ) :
    IsCompact (plateOrthogonalParameter (E:=E) k) := by
  apply (isCompact_closedBall (0 : E →L[ℝ] E) 1).of_isClosed_subset
    (plateOrthogonalParameter_closed k)
  intro P hP
  simpa [Metric.mem_closedBall,dist_zero_right] using hP.1

/-- Every compact parameter is an actual orthogonal projection of rank k. -/
theorem plateOrthogonalParameter_actual (k : ℕ) (P : E →L[ℝ] E)
    (hP : P ∈ plateOrthogonalParameter k) :
    ∃ H : Submodule ℝ E, Module.finrank ℝ H = k ∧
      ∀ v, (H.orthogonalProjection v : E) = P v := by
  let H := LinearMap.range P.toLinearMap
  have hp : LinearMap.IsProj H P.toLinearMap := by
    constructor
    · exact fun v => ⟨v,rfl⟩
    · rintro v ⟨w,rfl⟩
      exact hP.2.1 w
  have htrace := hp.trace
  refine ⟨H, by exact_mod_cast htrace.symm.trans hP.2.2.2, ?_⟩
  intro v
  apply Submodule.eq_orthogonalProjection_of_mem_of_inner_eq_zero
  · exact hp.map_mem v
  · intro w hw
    have he := hp.map_id w hw
    change P w = w at he
    rw [inner_sub_left, hP.2.2.1 v w, he, sub_self]

theorem plateOrthogonalParameter_contains (H : Submodule ℝ E) :
    H.subtypeL.comp H.orthogonalProjection ∈
      plateOrthogonalParameter (Module.finrank ℝ H) := by
  let P := H.subtypeL.comp H.orthogonalProjection
  have hp : LinearMap.IsProj H P.toLinearMap := by
    constructor
    · intro v; exact (H.orthogonalProjection v).property
    · intro v hv
      exact (H.orthogonalProjection_eq_self_iff).mpr hv
  refine ⟨?_,fun v => hp.map_id _ (hp.map_mem v),?_,hp.trace⟩
  · exact (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by
      change ‖(H.orthogonalProjection v : E)‖ ≤ 1*‖v‖
      exact (H.orthogonalProjection.le_opNorm v).trans (mul_le_mul_of_nonneg_right H.orthogonalProjection_norm_le (norm_nonneg _)))
  · exact fun v w => H.inner_orthogonalProjection_left_eq_right v w

/-- Exact zero set of the projected actual logarithm in an inverse collar. -/
theorem plateExp_log_zero_image (Exp Log : E → E) (S T : Set E)
    (hE : MapsTo Exp S T) (hL : MapsTo Log T S)
    (hEL : ∀ y ∈ T, Exp (Log y) = y)
    (hLE : ∀ v ∈ S, Log (Exp v) = v) (H : Submodule ℝ E) :
    {y ∈ T | Log y ∈ H} = Exp '' (S ∩ H) := by
  ext y
  constructor
  · rintro ⟨hy,hh⟩
    exact ⟨Log y,⟨hL hy,hh⟩,hEL y hy⟩
  · rintro ⟨v,⟨hv,hh⟩,rfl⟩
    exact ⟨hE hv,by rwa [hLE v hv]⟩

/-- Restricting Exp to the subspace gives a smooth injective parametrization
on an open subset of H and the ambient smooth Log is its left inverse. -/
theorem plateExp_subspace_chart (Exp Log : E → E) (S T : Set E)
    (hS : IsOpen S) (hExp : ContDiffOn ℝ ∞ Exp S)
    (hLog : ContDiffOn ℝ ∞ Log T)
    (hE : MapsTo Exp S T) (hL : MapsTo Log T S)
    (hEL : ∀ y ∈ T, Exp (Log y) = y)
    (hLE : ∀ v ∈ S, Log (Exp v) = v) (H : Submodule ℝ E) :
    let D := H.subtypeL ⁻¹' S
    let f := fun v : H => Exp (v:E)
    IsOpen D ∧ ContDiffOn ℝ ∞ f D ∧ InjOn f D ∧
      f '' D = {y ∈ T | Log y ∈ H} ∧
      (∀ v ∈ D, Log (f v) = (v:E)) ∧
      ContDiffOn ℝ ∞ Log (f '' D) := by
  dsimp
  refine ⟨hS.preimage H.subtypeL.continuous,
    hExp.comp H.subtypeL.contDiff.contDiffOn (fun _ h => h),?_,?_,?_,?_⟩
  · intro v hv w hw he
    apply Subtype.ext
    exact (hLE v hv).symm.trans ((congrArg Log he).trans (hLE w hw))
  · rw [plateExp_log_zero_image Exp Log S T hE hL hEL hLE H]
    ext y
    constructor
    · rintro ⟨v,hv,rfl⟩
      exact ⟨(v:E),⟨hv,v.property⟩,rfl⟩
    · rintro ⟨v,⟨hv,hH⟩,rfl⟩
      exact ⟨⟨v,hH⟩,hv,rfl⟩
  · exact fun v hv => hLE v hv
  · apply hLog.mono
    rintro y ⟨v,hv,rfl⟩
    exact hE hv

/-- The diffuse premise is on genuine local rank-k Exp patches, not
on a global closed submanifold. This gives an exact zero-residual law for
every compact projection parameter. -/
theorem plateOrthogonalParameter_zero_mass
    [MeasurableSpace E] (μ : Measure E) (Exp Log : E → E)
    (S T : Set E)
    (hE : MapsTo Exp S T) (hL : MapsTo Log T S)
    (hEL : ∀ y ∈ T, Exp (Log y) = y)
    (hLE : ∀ v ∈ S, Log (Exp v) = v)
    (k : ℕ) (P : E →L[ℝ] E) (hP : P ∈ plateOrthogonalParameter k)
    (hdiff : ∀ H : Submodule ℝ E, Module.finrank ℝ H = k →
      μ (Exp '' (S ∩ H)) = 0) :
    μ {y ∈ T | ‖Log y - P (Log y)‖ = 0} = 0 := by
  obtain ⟨H,hH,hproj⟩ := plateOrthogonalParameter_actual k P hP
  have he : {y ∈ T | ‖Log y - P (Log y)‖ = 0} = {y ∈ T | Log y ∈ H} := by
    ext y
    simp only [mem_setOf_eq, norm_eq_zero, sub_eq_zero, ← hproj]
    rw [show Log y = (H.orthogonalProjection (Log y) : E) ↔ (H.orthogonalProjection (Log y) : E) = Log y from eq_comm, Submodule.orthogonalProjection_eq_self_iff]
  rw [he, plateExp_log_zero_image Exp Log S T hE hL hEL hLE H]
  exact hdiff H hH

/-- Smooth inverse on the open collar implies injectivity of the
actual differential of the restricted Exp at every chart point. -/
theorem plateExp_subspace_immersion (Exp Log : E → E) (S T : Set E)
    (hS : IsOpen S) (hT : IsOpen T)
    (hExp : ContDiffOn ℝ ∞ Exp S) (hLog : ContDiffOn ℝ ∞ Log T)
    (hE : MapsTo Exp S T) (hLE : ∀ v ∈ S, Log (Exp v) = v)
    (H : Submodule ℝ E) (v : H) (hv : (v:E) ∈ S) :
    Function.Injective (fderiv ℝ (fun w : H => Exp (w:E)) v) := by
  let f := fun w : H => Exp (w:E)
  have hF : DifferentiableAt ℝ f v :=
    ((hExp.contDiffAt (hS.mem_nhds hv)).comp v H.subtypeL.contDiff.contDiffAt).differentiableAt
      (by simp)
  have hG : DifferentiableAt ℝ Log (f v) :=
    (hLog.contDiffAt (hT.mem_nhds (hE hv))).differentiableAt (by simp)
  have he : (fun w : H => Log (f w)) =ᶠ[nhds v] (fun w => (w:E)) := by
    filter_upwards [(hS.preimage H.subtypeL.continuous).mem_nhds hv] with w hw
    exact hLE w hw
  have hd : (fderiv ℝ Log (f v)).comp (fderiv ℝ f v) = H.subtypeL := by
    rw [← fderiv_comp v hG hF]
    change fderiv ℝ (fun w : H => Log (f w)) v = H.subtypeL
    rw [he.fderiv_eq]
    exact H.subtypeL.fderiv
  intro w w' hww
  apply Subtype.ext
  have ha := congrArg (fun L : H →L[ℝ] E => L w) hd
  have hb := congrArg (fun L : H →L[ℝ] E => L w') hd
  change fderiv ℝ Log (f v) (fderiv ℝ f v w) = (w:E) at ha
  change fderiv ℝ Log (f v) (fderiv ℝ f v w') = (w':E) at hb
  exact ha.symm.trans (by rw [hww]; exact hb)

end
end Falconer
