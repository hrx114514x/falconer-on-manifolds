import Falconer.FlowPrimitive

/-! Signed rescaling of the primitive on the whole closed unit interval. -/
open Set MeasureTheory
open scoped Interval
namespace Falconer
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

noncomputable def flowScaleTime (σ : ℝ) (hσ : |σ| ≤ 1) (t : FlowInterval) : FlowInterval :=
  ⟨σ * (t : ℝ), abs_le.mp (by
    rw [abs_mul]
    have ht : |(t : ℝ)| ≤ 1 := abs_le.mpr t.property
    calc
      |σ| * |(t : ℝ)| ≤ 1 * |(t : ℝ)| := mul_le_mul_of_nonneg_right hσ (abs_nonneg _)
      _ ≤ 1 := by simpa using ht)⟩

@[simp] theorem flowScaleTime_coe (σ : ℝ) (hσ : |σ| ≤ 1) (t : FlowInterval) :
    (flowScaleTime σ hσ t : ℝ) = σ * (t : ℝ) := rfl

theorem continuous_flowScaleTime (σ : ℝ) (hσ : |σ| ≤ 1) :
    Continuous (flowScaleTime σ hσ) :=
  (continuous_const.mul continuous_subtype_val).subtype_mk _

noncomputable def flowScalePath (σ : ℝ) (hσ : |σ| ≤ 1) (f : C(FlowInterval,E)) :
    C(FlowInterval,E) :=
  ⟨fun t => f (flowScaleTime σ hσ t), f.continuous.comp (continuous_flowScaleTime σ hσ)⟩

omit [NormedSpace ℝ E] [CompleteSpace E] in
theorem norm_flowScalePath_le (σ : ℝ) (hσ : |σ| ≤ 1) (f : C(FlowInterval,E)) :
    ‖flowScalePath σ hσ f‖ ≤ ‖f‖ :=
  (ContinuousMap.norm_le _ (norm_nonneg f)).mpr fun t =>
    ContinuousMap.norm_coe_le_norm f (flowScaleTime σ hσ t)

noncomputable def flowScaleCLM (σ : ℝ) (hσ : |σ| ≤ 1) :
    C(FlowInterval,E) →L[ℝ] C(FlowInterval,E) :=
  LinearMap.mkContinuous
    { toFun := flowScalePath σ hσ
      map_add' := fun f g => by ext t; rfl
      map_smul' := fun a f => by ext t; rfl } 1
    (fun f => by simpa using norm_flowScalePath_le σ hσ f)

omit [CompleteSpace E] in
theorem norm_flowScaleCLM_le (σ : ℝ) (hσ : |σ| ≤ 1) :
    ‖(flowScaleCLM σ hσ : C(FlowInterval,E) →L[ℝ] _)‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    (fun f => by simpa using norm_flowScalePath_le σ hσ f)

omit [CompleteSpace E] in
@[simp] theorem flowScaleCLM_apply (σ : ℝ) (hσ : |σ| ≤ 1)
    (f : C(FlowInterval,E)) (t : FlowInterval) :
    flowScaleCLM σ hσ f t = f (flowScaleTime σ hσ t) := rfl

theorem flowScale_primitive (σ : ℝ) (hσ : |σ| ≤ 1) (f : C(FlowInterval,E)) :
    flowScaleCLM σ hσ (flowPrimitiveCLM f) =
      σ • flowPrimitiveCLM (flowScaleCLM σ hσ f) := by
  ext t
  change (∫ x in (0:ℝ)..(σ * (t:ℝ)), f (flowClamp x)) =
    σ • ∫ x in (0:ℝ)..(t:ℝ), f (flowScaleTime σ hσ (flowClamp x))
  have he : (∫ x in (0:ℝ)..(t:ℝ), f (flowScaleTime σ hσ (flowClamp x))) =
      ∫ x in (0:ℝ)..(t:ℝ), f (flowClamp (σ * x)) := by
    apply intervalIntegral.integral_congr
    intro x hx
    have hx' : x ∈ FlowInterval :=
      uIcc_subset_Icc (show (0:ℝ) ∈ FlowInterval by constructor <;> norm_num) t.property hx
    let z : FlowInterval := ⟨x, hx'⟩
    change f (flowScaleTime σ hσ (flowClamp (z:ℝ))) =
      f (flowClamp (flowScaleTime σ hσ z : ℝ))
    simp only [flowClamp, projIcc_val]
  rw [he]
  simpa only [mul_zero] using
    (intervalIntegral.smul_integral_comp_mul_left (f := fun x => f (flowClamp x))
      (a := (0:ℝ)) (b := (t:ℝ)) σ).symm

end Falconer
