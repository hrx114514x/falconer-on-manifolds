import Falconer.FlowPrimitive
import Falconer.NormalChartDifferential

/-! The real path-space implicit step. At zero time scale, the residual
has identity derivative in the path variable, so no inversion of the
linearized differential equation is necessary. -/
open Set Filter
open scoped ContDiff Topology
namespace Falconer

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

noncomputable def flowConstPath : E →L[ℝ] C(FlowInterval,E) :=
  LinearMap.mkContinuous
    { toFun := ContinuousMap.const FlowInterval
      map_add' := by intros; ext; rfl
      map_smul' := by intros; ext; rfl } 1
    (fun x ↦ by
      rw [one_mul]
      exact (ContinuousMap.norm_le _ (norm_nonneg x)).mpr (fun _ ↦ le_rfl))

noncomputable def flowPathResidual
    (N : C(FlowInterval,E) → C(FlowInterval,E))
    (p : (ℝ × E) × C(FlowInterval,E)) : C(FlowInterval,E) :=
  p.2 - flowConstPath p.1.2 - p.1.1 • flowPrimitiveCLM (N p.2)

theorem contDiffAt_flowPathResidual
    {N : C(FlowInterval,E) → C(FlowInterval,E)}
    {p : (ℝ × E) × C(FlowInterval,E)} (hN : ContDiffAt ℝ ∞ N p.2) :
    ContDiffAt ℝ ∞ (flowPathResidual N) p := by
  have hN' := hN.comp p contDiffAt_snd
  let J : C(FlowInterval,E) →L[ℝ] C(FlowInterval,E) := flowPrimitiveCLM
  have hJ₀ : ContDiff ℝ ∞ J := J.contDiff
  have hJ : ContDiffAt ℝ ∞ (fun p : (ℝ × E) × C(FlowInterval,E) ↦
      flowPrimitiveCLM (N p.2)) p :=
    hJ₀.contDiffAt.comp p hN'
  have hc : ContDiffAt ℝ ∞ (fun p : (ℝ × E) × C(FlowInterval,E) ↦ flowConstPath p.1.2) p :=
    flowConstPath.contDiff.contDiffAt.comp p (contDiffAt_snd.comp p contDiffAt_fst)
  exact (contDiffAt_snd.sub hc).sub ((contDiffAt_fst.comp p contDiffAt_fst).smul hJ)

theorem hasFDerivAt_flowPathResidual_zero_scale
    (N : C(FlowInterval,E) → C(FlowInterval,E)) (x : E) (γ : C(FlowInterval,E)) :
    HasFDerivAt (fun c ↦ flowPathResidual N ((0,x),c))
      (ContinuousLinearMap.id ℝ C(FlowInterval,E)) γ := by
  simpa only [flowPathResidual, zero_smul, sub_zero] using
    (hasFDerivAt_id γ).sub_const (flowConstPath x)

/-- For any smooth superposition candidate N, construct a common local
smooth solution of the path-space integral equation. This does not
assert that N is supplied by a given vector field. -/
theorem exists_smooth_flowPath_fixedPoint
    {N : C(FlowInterval,E) → C(FlowInterval,E)} (x₀ : E)
    (hN : ContDiffAt ℝ ∞ N (flowConstPath x₀)) :
    ∃ A : Set (ℝ × E), IsOpen A ∧ (0,x₀) ∈ A ∧
      ∃ γ : ℝ × E → C(FlowInterval,E),
        ContDiffAt ℝ ∞ γ (0,x₀) ∧ γ (0,x₀) = flowConstPath x₀ ∧
        ∀ p ∈ A, γ p = flowConstPath p.2 + p.1 • flowPrimitiveCLM (N (γ p)) := by
  let P := ℝ × E
  let Y := C(FlowInterval,E)
  let p₀ : P := (0,x₀)
  let y₀ : Y := flowConstPath x₀
  let F := flowPathResidual N
  have hF : ContDiffAt ℝ ∞ F (p₀,y₀) := contDiffAt_flowPathResidual hN
  have hD := (hF.differentiableAt (by simp)).hasFDerivAt
  have hL (u : Y) : fderiv ℝ F (p₀,y₀) (0,u) = (ContinuousLinearEquiv.refl ℝ Y) u := by
    have hinc : HasFDerivAt (fun v : Y ↦ (p₀,v)) (ContinuousLinearMap.inr ℝ P Y) y₀ := by
      simpa only [ContinuousLinearMap.inr] using
        (hasFDerivAt_const p₀ y₀).prodMk (hasFDerivAt_id y₀)
    have hD' := hD.comp y₀ hinc
    have he := congrArg (fun H : Y →L[ℝ] Y ↦ H u)
      (hD'.fderiv.symm.trans (hasFDerivAt_flowPathResidual_zero_scale N x₀ y₀).fderiv)
    exact he
  obtain ⟨e,he₀,het₀,he,hsym,hparam⟩ :=
    exists_joint_local_inverse_of_fiber_derivative F (p₀,y₀)
      (ContinuousLinearEquiv.refl ℝ Y) (by simp) hF hD hL
  have hz₀ : F (p₀,y₀) = 0 := by simp [F, p₀, y₀, flowPathResidual]
  rw [hz₀] at het₀ hsym
  let A := (fun p : P ↦ (p,(0 : Y))) ⁻¹' e.target
  let γ := fun p : P ↦ (e.symm (p,(0 : Y))).2
  have harg : ContDiffAt ℝ ∞ (fun p : P ↦ (p,(0 : Y))) p₀ :=
    contDiffAt_id.prodMk contDiffAt_const
  refine ⟨A,e.open_target.preimage (continuous_id.prodMk continuous_const),het₀,γ,
    (hsym.comp p₀ harg).snd,?_,?_⟩
  · have hre : (e (p₀,y₀)) = (p₀,(0 : Y)) := by
      change ((e : P × Y → P × Y) (p₀,y₀)) = _
      rw [he]
      simp [hz₀]
    exact congrArg Prod.snd (hre ▸ e.left_inv he₀)
  · intro p hp
    have hp' : (p,(0 : Y)) ∈ e.target := hp
    have hR : ((e : P × Y → P × Y) (e.symm (p,(0 : Y)))) = (p,(0 : Y)) :=
      e.right_inv hp'
    rw [he] at hR
    have hval : F (p,γ p) = 0 := by
      have hh := congrArg Prod.snd hR
      change F ((e.symm (p,(0 : Y))).1, γ p) = 0 at hh
      rwa [hparam _ hp'] at hh
    exact sub_eq_zero.mp (by simpa [F,flowPathResidual,sub_sub] using hval)

end Falconer
