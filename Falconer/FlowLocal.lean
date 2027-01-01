import Falconer.FlowSuperposition
import Falconer.FlowJointEquation
import Falconer.FlowSignedEndpoint

/-! Jointly smooth real local flows from the path-space construction. -/
open Set Metric
open scoped ContDiff
namespace Falconer

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

noncomputable def flowEndpointCLM : C(FlowInterval,E) →L[ℝ] E :=
  LinearMap.mkContinuous
    { toFun := fun p ↦ p flowUnitTime
      map_add' := by intro _ _; rfl
      map_smul' := by intro _ _; rfl } 1
    (fun p ↦ by simpa using ContinuousMap.norm_coe_le_norm p flowUnitTime)

/-- Real local flow on a common signed time interval and an open ball of
initial values. The flow is jointly smooth on the entire displayed product. -/
theorem exists_contDiffOn_coordinate_flow {U : Set E} {f : E → E}
    (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ f U) {x₀ : E} (hx : x₀ ∈ U) :
    ∃ r > (0 : ℝ), ∃ F : ℝ × E → E,
      ContDiffOn ℝ ∞ F (Ioo (-r) r ×ˢ ball x₀ r) ∧
      (∀ x ∈ ball x₀ r, F (0,x) = x ∧
        ∀ t ∈ Ioo (-r) r, F (t,x) ∈ U ∧
          HasDerivAt (fun s : ℝ ↦ F (s,x)) (f (F (t,x))) t) := by
  let O := flowMapsInto (T := FlowInterval) U
  let N := flowSuperpose (T := FlowInterval) f
  have hO : IsOpen O := isOpen_flowMapsInto hU
  have hN : ContDiffOn ℝ ∞ N O := contDiffOn_flowSuperpose_infty hU hf
  have hconst : flowConstPath x₀ ∈ O := fun _ ↦ hx
  obtain ⟨A,W,hA,hW,hA₀,hW₀,hWO,P,hP,hP₀,hsol⟩ :=
    exists_smooth_flowPath_fixedPoint_on x₀ hO hconst hN
  obtain ⟨R,hR,hRW⟩ := Metric.isOpen_iff.mp hW _ hW₀
  let A' := A ∩ P ⁻¹' ball (flowConstPath x₀) R
  have hA' : IsOpen A' := hP.continuousOn.isOpen_inter_preimage hA isOpen_ball
  have hA'₀ : (0,x₀) ∈ A' := by
    refine ⟨hA₀,?_⟩
    change P (0,x₀) ∈ ball (flowConstPath x₀) R
    rw [hP₀]
    exact mem_ball_self hR
  obtain ⟨r,hr,hrA⟩ := Metric.isOpen_iff.mp hA' _ hA'₀
  have hprod {t : ℝ} (ht : |t| < r) {x : E} (hx' : x ∈ ball x₀ r) : (t,x) ∈ A' := by
    apply hrA
    change dist (t,x) (0,x₀) < r
    rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, sub_zero]
    exact ⟨ht,hx'⟩
  let F := fun p : ℝ × E ↦ flowEndpointCLM (P p)
  refine ⟨r,hr,F,?_,?_⟩
  · have hPC : ContDiffOn ℝ ∞ P (Ioo (-r) r ×ˢ ball x₀ r) :=
      hP.mono (fun p hp ↦ (hprod (abs_lt.mpr hp.1) hp.2).1)
    let ev : C(FlowInterval,E) →L[ℝ] E := flowEndpointCLM
    have hev : ContDiff ℝ ∞ ev := ev.contDiff
    exact hev.comp_contDiffOn hPC
  · intro x hx'
    have hPA (t : ℝ) (ht : |t| < r) : (t,x) ∈ A := (hprod ht hx').1
    have hball (t : ℝ) (ht : |t| < r) : ‖P (t,x) - flowConstPath x₀‖ < R := by
      simpa [dist_eq_norm] using (hprod ht hx').2
    have hB (t : ℝ) (ht : |t| < r) (s : FlowInterval) :
        N (P (t,x)) s = f (P (t,x) s) :=
      flowSuperpose_apply hf.continuousOn (hWO (hsol (t,x) (hPA t ht)).1) s
    have hfix (t : ℝ) (ht : |t| < r) :
        P (t,x) = flowConstPath x + t • flowPrimitiveCLM (N (P (t,x))) :=
      sub_eq_zero.mp (by simpa [flowPathResidual,sub_sub] using (hsol (t,x) (hPA t ht)).2.1)
    have huq (t : ℝ) (ht : |t| < r) (γ B' : C(FlowInterval,E))
        (hγ : ‖γ - flowConstPath x₀‖ < R)
        (hB' : ∀ s, B' s = f (γ s))
        (hfix' : γ = flowConstPath x + t • flowPrimitiveCLM B') : γ = P (t,x) := by
      have hγW : γ ∈ W := hRW (by simpa [mem_ball,dist_eq_norm] using hγ)
      have hEq : B' = N γ := by
        ext s
        rw [hB', flowSuperpose_apply hf.continuousOn (hWO hγW)]
      rw [hEq] at hfix'
      apply (hsol (t,x) (hPA t ht)).2.2 γ hγW
      simpa [flowPathResidual,sub_sub] using sub_eq_zero.mpr hfix'
    have hs := flowEvalEndpoint_coherence f x (fun t ↦ P (t,x)) (fun t ↦ N (P (t,x)))
      hB hfix hball huq
    refine ⟨?_,fun t ht ↦ ⟨hWO (hsol (t,x) (hPA t (abs_lt.mpr ht))).1 flowUnitTime,?_⟩⟩
    · have he := hfix 0 (by simpa using hr)
      change P (0,x) flowUnitTime = x
      rw [he, zero_smul, add_zero]
      rfl
    · apply hasDerivAt_flowEvalEndpoint f x (fun t ↦ P (t,x)) (fun t ↦ N (P (t,x)))
        (abs_lt.mpr ht) hB _ hs
      intro u hu s
      exact congrArg (fun p : C(FlowInterval,E) ↦ p s) (hfix u hu)

end Falconer
