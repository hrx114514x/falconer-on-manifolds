import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Tactic.NormNum
import Mathlib.Order.Interval.Set.ProjIcc

/-! The bounded primitive for the real Banach-path flow equation.
Extend continuously to all time using the canonical interval projection. -/
open Set MeasureTheory
open scoped Interval
namespace Falconer
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
abbrev FlowInterval := Icc (-1 : ℝ) 1

noncomputable def flowClamp (x : ℝ) : FlowInterval := projIcc (-1) 1 (by norm_num) x

theorem continuous_flowClamp : Continuous flowClamp :=
  (continuous_const.max (continuous_const.min continuous_id)).subtype_mk _

noncomputable def flowPrimitiveFun (f : C(FlowInterval, E)) (t : ℝ) : E :=
  ∫ x in (0 : ℝ)..t, f (flowClamp x)

theorem hasDerivAt_flowPrimitiveFun (f : C(FlowInterval, E)) (t : ℝ) :
    HasDerivAt (flowPrimitiveFun f) (f (flowClamp t)) t := by
  have h := f.continuous.comp continuous_flowClamp
  exact intervalIntegral.integral_hasDerivAt_right (h.intervalIntegrable _ _)
    h.aestronglyMeasurable.stronglyMeasurableAtFilter h.continuousAt

noncomputable def flowPrimitivePath (f : C(FlowInterval, E)) : C(FlowInterval,E) :=
  ⟨fun t => flowPrimitiveFun f t,
    (continuous_iff_continuousAt.mpr fun t =>
      (hasDerivAt_flowPrimitiveFun f t).continuousAt).comp continuous_subtype_val⟩

theorem norm_flowPrimitivePath_le (f : C(FlowInterval,E)) : ‖flowPrimitivePath f‖ ≤ ‖f‖ := by
  apply (ContinuousMap.norm_le (flowPrimitivePath f) (norm_nonneg _)).mpr
  intro t
  change ‖∫ x in (0:ℝ)..(t:ℝ), f (flowClamp x)‖ ≤ ‖f‖
  have ht : |(t:ℝ) - 0| ≤ 1 := by rw [sub_zero, abs_le]; exact t.property
  calc
    _ ≤ ‖f‖ * |(t:ℝ) - 0| := intervalIntegral.norm_integral_le_of_norm_le_const
      (fun x _ => ContinuousMap.norm_coe_le_norm f (flowClamp x))
    _ ≤ ‖f‖ := by simpa using mul_le_mul_of_nonneg_left ht (norm_nonneg f)

noncomputable def flowPrimitiveCLM : C(FlowInterval,E) →L[ℝ] C(FlowInterval,E) :=
  LinearMap.mkContinuous
    { toFun := flowPrimitivePath
      map_add' := fun f g => by
        ext t
        change (∫ x in (0:ℝ)..(t:ℝ), f (flowClamp x) + g (flowClamp x)) = _
        exact intervalIntegral.integral_add
          ((f.continuous.comp continuous_flowClamp).intervalIntegrable _ _)
          ((g.continuous.comp continuous_flowClamp).intervalIntegrable _ _)
      map_smul' := fun r f => by
        ext t
        change (∫ x in (0:ℝ)..(t:ℝ), r • f (flowClamp x)) = _
        exact intervalIntegral.integral_smul r _ } 1
    (fun f => by simpa using norm_flowPrimitivePath_le f)

theorem norm_flowPrimitiveCLM_le : ‖(flowPrimitiveCLM : C(FlowInterval,E) →L[ℝ] _)‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    (fun f => by simpa using norm_flowPrimitivePath_le f)

theorem hasDerivAt_flowPrimitiveFun_at_interval (f : C(FlowInterval,E)) (t : FlowInterval) :
    HasDerivAt (flowPrimitiveFun f) (f t) (t:ℝ) := by
  simpa only [flowClamp, projIcc_val] using hasDerivAt_flowPrimitiveFun f (t:ℝ)

/-- A continuous solution of the integral path equation yields a
differentiable trajectory with the correct initial condition and ODE. -/
theorem flow_equation_of_primitive_fixedPoint
    (f : E → E) (γ g : C(FlowInterval,E)) (x : E) (ε : ℝ)
    (hg : ∀ t, g t = f (γ t))
    (hfixed : ∀ t, γ t = x + ε • (flowPrimitiveCLM g) t) :
    ∃ c : ℝ → E, c 0 = x ∧ (∀ t : FlowInterval, c t = γ t) ∧
      ∀ t : FlowInterval, HasDerivAt c (ε • f (c t)) (t : ℝ) := by
  let c := fun t ↦ x + ε • flowPrimitiveFun g t
  have heq : ∀ t : FlowInterval, c t = γ t := fun t ↦ (hfixed t).symm
  refine ⟨c, by simp [c,flowPrimitiveFun], heq, ?_⟩
  intro t
  have h : HasDerivAt c (ε • g t) (t : ℝ) :=
    ((hasDerivAt_flowPrimitiveFun_at_interval g t).const_smul ε).const_add x
  rwa [hg t, ← heq t] at h

end Falconer
