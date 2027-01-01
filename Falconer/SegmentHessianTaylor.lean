import Falconer.CompactParametricIntegral
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Comp

/-! Exact second-order segment integration, with no division by displacement. -/

open Set MeasureTheory
open scoped ContDiff

namespace Falconer

theorem segment_second_order_integral
    {f d g : ℝ → ℝ}
    (hd : ∀ t ∈ Icc (0:ℝ) 1, HasDerivAt f (d t) t)
    (hg : ∀ t ∈ Icc (0:ℝ) 1, HasDerivAt d (g t) t)
    (hc : ContinuousOn g (Icc 0 1)) :
    f 1 - f 0 - d 0 = ∫ t in (0:ℝ)..1, (1-t) * g t := by
  have hder (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
      HasDerivAt (fun s => f s + (1-s) * d s) ((1-t) * g t) t := by
    have hlin : HasDerivAt (fun s : ℝ => 1-s) (-1) t := by
      simpa using (hasDerivAt_const t (1:ℝ)).sub (hasDerivAt_id t)
    convert (hd t ht).add (hlin.mul (hg t ht)) using 1; ring
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t ht => hder t (by rwa [uIcc_of_le zero_le_one] at ht))
    (((continuousOn_const.sub continuousOn_id).mul hc).intervalIntegrable_of_Icc zero_le_one)
  rw [hi]
  ring

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The Hessian is a supplied derivative of the actual first differential.
This formulation also applies on a segment inside an open coordinate chart. -/
theorem segment_hessian_taylor_at_critical
    {f : E → ℝ} {D : E → E →L[ℝ] ℝ}
    {H : E → E →L[ℝ] E →L[ℝ] ℝ} (u : E)
    (hD : ∀ t ∈ Icc (0:ℝ) 1, HasFDerivAt f (D (t • u)) (t • u))
    (hH : ∀ t ∈ Icc (0:ℝ) 1, HasFDerivAt D (H (t • u)) (t • u))
    (hc : ContinuousOn (fun t : ℝ => H (t • u) u u) (Icc 0 1))
    (hcrit : D 0 = 0) :
    f u - f 0 = ∫ t in (0:ℝ)..1, (1-t) * H (t • u) u u := by
  have hcurve (t : ℝ) : HasDerivAt (fun s : ℝ => s • u) u t := by
    simpa using (hasDerivAt_id t).smul_const u
  have h₁ (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
      HasDerivAt (fun s : ℝ => f (s • u)) (D (t • u) u) t :=
    (hD t ht).comp_hasDerivAt t (hcurve t)
  have h₂ (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
      HasDerivAt (fun s : ℝ => D (s • u) u) (H (t • u) u u) t := by
    have he := (ContinuousLinearMap.apply ℝ ℝ u).hasFDerivAt (x := D (t • u))
    exact he.comp_hasDerivAt t ((hH t ht).comp_hasDerivAt t (hcurve t))
  simpa [hcrit] using segment_second_order_integral h₁ h₂ hc


/-- The normalized segment average uses the mass-one weight 2(1-t). -/
noncomputable def averagedSegmentHessian (H : E → E →L[ℝ] E →L[ℝ] ℝ) (u : E) :
    E →L[ℝ] E →L[ℝ] ℝ :=
  ∫ t in (0:ℝ)..1, (2 * (1-t)) • H (t • u)

theorem averagedSegmentHessian_apply
    (H : E → E →L[ℝ] E →L[ℝ] ℝ) (u v w : E)
    (hC : ContinuousOn (fun t : ℝ => H (t • u)) (Icc 0 1)) :
    averagedSegmentHessian H u v w = ∫ t in (0:ℝ)..1, (2*(1-t)) * H (t • u) v w := by
  have hweight : Continuous (fun t : ℝ => 2*(1-t)) := by fun_prop
  have hW : ContinuousOn (fun t : ℝ => (2*(1-t)) • H (t • u)) (Icc 0 1) :=
    hweight.continuousOn.smul hC
  have hi : IntervalIntegrable (fun t : ℝ => (2*(1-t)) • H (t • u)) volume 0 1 :=
    hW.intervalIntegrable_of_Icc zero_le_one
  have hV : ContinuousOn (fun t : ℝ => ((2*(1-t)) • H (t • u)) v) (Icc 0 1) :=
    hW.clm_apply continuousOn_const
  have hiV : IntervalIntegrable (fun t : ℝ => ((2*(1-t)) • H (t • u)) v) volume 0 1 :=
    hV.intervalIntegrable_of_Icc zero_le_one
  unfold averagedSegmentHessian
  rw [ContinuousLinearMap.intervalIntegral_apply hi v,
    ContinuousLinearMap.intervalIntegral_apply
      hiV w]
  rfl

theorem segment_hessian_taylor_eq_average
    {f : E → ℝ} {D : E → E →L[ℝ] ℝ}
    {H : E → E →L[ℝ] E →L[ℝ] ℝ} (u : E)
    (hD : ∀ t ∈ Icc (0:ℝ) 1, HasFDerivAt f (D (t • u)) (t • u))
    (hH : ∀ t ∈ Icc (0:ℝ) 1, HasFDerivAt D (H (t • u)) (t • u))
    (hC : ContinuousOn (fun t : ℝ => H (t • u)) (Icc 0 1)) (hcrit : D 0 = 0) :
    f u - f 0 = averagedSegmentHessian H u u u / 2 := by
  rw [segment_hessian_taylor_at_critical u hD hH
    ((hC.clm_apply continuousOn_const).clm_apply continuousOn_const) hcrit,
    averagedSegmentHessian_apply H u u u hC]
  simp_rw [mul_assoc]
  rw [intervalIntegral.integral_const_mul]
  ring


/-- Compact-time averaging preserves all supplied joint parameter derivatives. -/
theorem contDiff_weightedSegmentAverage
    {P W : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [ProperSpace P]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
    (n : ℕ) {H : P → ℝ → W} (hH : ContDiff ℝ n (Function.uncurry H)) :
    ContDiff ℝ n (fun p => ∫ t in (0:ℝ)..1, (2*(1-t)) • H p t) := by
  let G (p : P) (t : ℝ) := (2*(1-t)) • H p t
  have hw : ContDiff ℝ n (fun z : P × ℝ => 2*(1-z.2))  :=
    contDiff_const.mul (contDiff_const.sub contDiff_snd)
  have hg : ContDiff ℝ n (Function.uncurry G) := hw.smul hH
  have hi := contDiff_compactIntegral (ν := volume) (S := Icc (0:ℝ) 1) isCompact_Icc n hg
  simpa only [G, intervalIntegral.integral_of_le zero_le_one, integral_Icc_eq_integral_Ioc] using hi


theorem integral_segmentWeight_one : (∫ t in (0:ℝ)..1, 2*(1-t)) = 1 := by
  have hw : Continuous (fun t : ℝ => 2*(1-t)) := by fun_prop
  have hd (t : ℝ) : HasDerivAt (fun s : ℝ => 2*s - s^2) (2*(1-t)) t := by
    convert (((hasDerivAt_id t).const_mul (2:ℝ)).sub ((hasDerivAt_id t).mul (hasDerivAt_id t))) using 1
    · funext x; simp only [id_eq]; ring
    · simp only [id_eq]; ring
  have hh := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
    (hw.intervalIntegrable 0 1)
  norm_num at hh ⊢
  exact hh

/-- A positive unit-mass segment average inherits a pointwise operator
perturbation radius unchanged. -/
theorem norm_weightedSegmentAverage_sub_le
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
    {H : ℝ → W} (hH : ContinuousOn H (Icc (0:ℝ) 1))
    (A : W) {ε : ℝ} (hε : 0 ≤ ε)
    (hbound : ∀ t ∈ Icc (0:ℝ) 1, ‖H t - A‖ ≤ ε) :
    ‖(∫ t in (0:ℝ)..1, (2*(1-t)) • H t) - A‖ ≤ ε := by
  let w := fun t : ℝ => 2*(1-t)
  have hw : Continuous w := by unfold w; fun_prop
  have h₁ : IntervalIntegrable (fun t => w t • H t) volume 0 1 :=
    (hw.continuousOn.smul hH).intervalIntegrable_of_Icc zero_le_one
  have h₂ : IntervalIntegrable (fun t => w t • A) volume 0 1 :=
    (hw.smul continuous_const).intervalIntegrable _ _
  have hint : (∫ t in (0:ℝ)..1, w t • A) = A := by
    rw [intervalIntegral.integral_smul_const]
    change (∫ t in (0:ℝ)..1, 2*(1-t)) • A = A
    rw [integral_segmentWeight_one, one_smul]
  change ‖(∫ t in (0:ℝ)..1, w t • H t) - A‖ ≤ ε
  rw [← hint, ← intervalIntegral.integral_sub h₁ h₂]
  simp_rw [← smul_sub]
  have him := intervalIntegral.norm_integral_le_of_norm_le
    (f := fun t => w t • (H t - A)) (g := fun t => ε * w t)
    (μ := volume) (a := 0) (b := 1)
  have ha : ∀ᵐ t ∂volume.restrict (Set.uIoc (0:ℝ) 1), ‖w t • (H t - A)‖ ≤ ε*w t := by
    filter_upwards [ae_restrict_mem measurableSet_uIoc] with t ht
    have ht' : t ∈ Icc (0:ℝ) 1 := by
      rw [uIoc_of_le zero_le_one] at ht
      exact Ioc_subset_Icc_self ht
    have hp : 0 ≤ w t := by dsimp [w]; linarith [ht'.2]
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hp, mul_comm ε]
    exact mul_le_mul_of_nonneg_left (hbound t ht') hp
  have he := him ha ((continuous_const.mul hw).intervalIntegrable _ _)
  rwa [intervalIntegral.integral_const_mul, show (∫ t in (0:ℝ)..1, w t) = 1 from
    integral_segmentWeight_one, mul_one, abs_of_nonneg hε] at he


@[simp] theorem averagedSegmentHessian_zero (H : E → E →L[ℝ] E →L[ℝ] ℝ) :
    averagedSegmentHessian H 0 = H 0 := by
  unfold averagedSegmentHessian
  simp_rw [smul_zero]
  rw [intervalIntegral.integral_smul_const (fun t : ℝ => 2*(1-t)) (H 0),
    integral_segmentWeight_one, one_smul]

theorem averagedSegmentHessian_symmetric
    (H : E → E →L[ℝ] E →L[ℝ] ℝ) (u v w : E)
    (hC : ContinuousOn (fun t : ℝ => H (t • u)) (Icc 0 1))
    (hS : ∀ t ∈ Icc (0:ℝ) 1, H (t • u) v w = H (t • u) w v) :
    averagedSegmentHessian H u v w = averagedSegmentHessian H u w v := by
  rw [averagedSegmentHessian_apply H u v w hC, averagedSegmentHessian_apply H u w v hC]
  apply intervalIntegral.integral_congr
  intro t ht
  exact congrArg (fun x : ℝ => (2*(1-t)) * x) (hS t (by rwa [uIcc_of_le zero_le_one] at ht))

end Falconer
