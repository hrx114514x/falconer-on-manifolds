import Falconer.RenScalarAtomCollision

namespace Falconer
noncomputable section
open MeasureTheory Set Finset
open scoped ENNReal BigOperators
open Classical
set_option maxHeartbeats 2000000
variable {ι : Type*} [Fintype ι]

theorem renProjectionSincSq_le_one (x : ℝ) : projectionSincSq x≤1 := by
  by_cases hx : x=0
  · simp [projectionSincSq,hx]
  · rw [projectionSincSq,if_neg hx]
    have H : |Real.sin x/x|≤1 := by
      rw [abs_div,div_le_one (abs_pos.mpr hx)]
      exact Real.abs_sin_le_abs
    simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) H 2

theorem renProjectionSincSq_decay (x : ℝ) :
    projectionSincSq x ≤ 4/(1+|x|)^2 := by
  by_cases hx : |x|≤1
  · apply (renProjectionSincSq_le_one x).trans
    apply (le_div_iff₀ (by positivity)).mpr
    have H := abs_nonneg x
    nlinarith [mul_nonneg (show 0≤1-|x| by linarith) (show 0≤3+|x| by positivity)]
  · have hx' : x≠0 := by intro H; subst x; simp at hx
    have h₁ : 1≤|x| := le_of_lt (lt_of_not_ge hx)
    rw [projectionSincSq,if_neg hx',div_pow]
    apply (div_le_div_iff₀ (sq_pos_of_ne_zero hx') (by positivity)).mpr
    have H : Real.sin x^2≤1 := by nlinarith [Real.sin_sq_add_cos_sq x,sq_nonneg (Real.cos x)]
    have H' := mul_le_mul_of_nonneg_right H (sq_nonneg (1+|x|))
    have H'' : (1+|x|)^2≤4*x^2 := by
      rw [←sq_abs x]
      nlinarith [mul_nonneg (show 0≤|x|-1 by linarith) (show 0≤3*|x|+1 by positivity)]
    linarith

def renSincPair (w x : ι→ℝ) (H : ℝ) :=
  ∑ i,∑j,w i*w j*projectionSincSq (H*(x i-x j))

theorem renSincPair_nonneg (w x : ι→ℝ) (hw : ∀i,0≤w i) (H : ℝ) :
    0≤renSincPair w x H := by
  apply Finset.sum_nonneg
  intro i _
  apply Finset.sum_nonneg
  intro j _
  exact mul_nonneg (mul_nonneg (hw i) (hw j)) (projectionSincSq_nonneg _)

theorem renSincPair_lower (w x : ι→ℝ) (hw : ∀i,0≤w i)
    {h : ℝ} (hh : 0<h) :
    (2/Real.pi)^2*renCollisionMass w x h 0 ≤ renSincPair w x h⁻¹ := by
  unfold renCollisionMass renSincPair
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j _
  by_cases H : |x i-x j-0|≤h
  · rw [if_pos H,mul_comm ((2/Real.pi)^2)]
    apply mul_le_mul_of_nonneg_left _ (mul_nonneg (hw i) (hw j))
    apply projectionSincSq_lower
    rw [abs_mul,abs_of_pos (inv_pos.mpr hh)]
    exact (mul_le_mul_of_nonneg_left (by simpa using H) (inv_nonneg.mpr hh.le)).trans
      (by rw [inv_mul_cancel₀ hh.ne']; linarith [Real.two_le_pi])
  · rw [if_neg H,mul_zero]
    exact mul_nonneg (mul_nonneg (hw i) (hw j)) (projectionSincSq_nonneg _)

theorem renSincPair_upper (w x : ι→ℝ) (hw : ∀i,0≤w i)
    {h : ℝ} (hh : 0<h) :
    renSincPair w x h⁻¹ ≤
      4*(∑' j : ℤ, TranslatedBinCollision.offsetWeight j)*renCollisionMass w x h 0 := by
  let μ := renAtomLaw w x
  letI := renAtomLaw_finitemeasure w x
  let K := fun p : ℝ×ℝ => projectionSincSq (h⁻¹*(p.1-p.2))
  have hK : Measurable K := by
    unfold K projectionSincSq
    apply Measurable.ite (measurableSet_eq_fun (by fun_prop) measurable_const) measurable_const
    fun_prop
  have hS : (∫⁻ p, ENNReal.ofReal (K p) ∂μ.prod μ) =
      ENNReal.ofReal (renSincPair w x h⁻¹) := by
    rw [renAtomLaw_pair w x (f:=fun p=>ENNReal.ofReal (K p)) (hK.ennreal_ofReal)]
    unfold renSincPair
    rw [ENNReal.ofReal_sum_of_nonneg]
    · apply Finset.sum_congr rfl
      intro i _
      rw [ENNReal.ofReal_sum_of_nonneg]
      · apply Finset.sum_congr rfl
        intro j _
        rw [ENNReal.ofReal_mul (mul_nonneg (hw i) (hw j)),ENNReal.ofReal_mul (hw i)]
      · intro j _
        exact mul_nonneg (mul_nonneg (hw i) (hw j)) (projectionSincSq_nonneg _)
    · intro i _
      exact Finset.sum_nonneg fun j _=>mul_nonneg (mul_nonneg (hw i) (hw j)) (projectionSincSq_nonneg _)
  have hB : (∫⁻ p, ENNReal.ofReal (K p) ∂μ.prod μ) ≤
      ENNReal.ofReal 4 * ∫⁻ p, ENNReal.ofReal (TranslatedBinCollision.collisionKernel h p) ∂μ.prod μ := by
    rw [←lintegral_const_mul _ (by unfold TranslatedBinCollision.collisionKernel; fun_prop)]
    apply lintegral_mono
    intro p
    change ENNReal.ofReal (K p) ≤ ENNReal.ofReal 4 * ENNReal.ofReal (TranslatedBinCollision.collisionKernel h p)
    rw [←ENNReal.ofReal_mul (by norm_num)]
    apply ENNReal.ofReal_le_ofReal
    dsimp [K,TranslatedBinCollision.collisionKernel]
    have H := renProjectionSincSq_decay (h⁻¹*(p.1-p.2))
    simpa [abs_mul,abs_of_pos (inv_pos.mpr hh),div_eq_mul_inv,mul_comm,mul_left_comm,mul_assoc] using H
  have H := hB.trans (mul_le_mul_left' (TranslatedBinCollision.kernel_integral_bound hh μ μ) _)
  rw [hS] at H
  dsimp [μ] at H
  rw [renAtomLaw_collision _ _ hw,one_mul,←ENNReal.rpow_add_of_nonneg _ _ (by norm_num) (by norm_num)] at H
  norm_num at H
  have hT : 0≤∑' j : ℤ, TranslatedBinCollision.offsetWeight j :=
    tsum_nonneg TranslatedBinCollision.offsetWeight_nonneg
  have H4 : (4:ℝ≥0∞)=ENNReal.ofReal 4 := by norm_num
  rw [H4,←mul_assoc,←ENNReal.ofReal_mul (by norm_num),←ENNReal.ofReal_mul (mul_nonneg (by norm_num) hT)] at H
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (mul_nonneg (by norm_num) hT) (renCollisionMass_nonneg w x hw _ _))).mp H

/-- Exact finite triangular Fourier identity, including repeated labels
and frequency zero. -/
theorem renSincPair_triangular (w x : ι→ℝ) (H : ℝ) :
    renSincPair w x H =
      2*∫ r in (0:ℝ)..1, (1-r)*‖renFiniteChar w x (2*H*r)‖^2 := by
  have hcos (r : ℝ) : ∑ i,∑j,w i*w j*Real.cos (2*H*r*(x i-x j)) =
      ‖renFiniteChar w x (2*H*r)‖^2 := by
    have h := renFiniteChar_pair_cosine w x (2*H*r) 0
    simpa only [zero_sub,mul_neg,Real.cos_neg,mul_zero,Real.cos_zero,one_mul] using h
  unfold renSincPair
  simp_rw [projectionSincSq_triangular,intervalIntegral.integral_of_le (by norm_num : (0:ℝ)≤1)]
  have he (i j : ι) : w i*w j*(2*∫r in Ioc (0:ℝ) 1,(1-r)*Real.cos (2*(H*(x i-x j))*r)) =
      ∫r in Ioc (0:ℝ) 1,2*(1-r)*(w i*w j*Real.cos (2*H*r*(x i-x j))) := by
    rw [←integral_const_mul,←integral_const_mul]
    apply setIntegral_congr_fun measurableSet_Ioc
    intro r _
    dsimp only
    rw [show 2*(H*(x i-x j))*r=2*H*r*(x i-x j) by ring]
    ring
  simp_rw [he]
  have hi (i j : ι) : IntegrableOn (fun r : ℝ =>2*(1-r)*(w i*w j*Real.cos (2*H*r*(x i-x j)))) (Ioc (0:ℝ) 1) volume := by
    apply Continuous.integrableOn_Ioc
    fun_prop
  have hh (i : ι) : (∑ j,∫r in Ioc (0:ℝ) 1,2*(1-r)*(w i*w j*Real.cos (2*H*r*(x i-x j)))) =
      ∫r in Ioc (0:ℝ) 1,∑j,2*(1-r)*(w i*w j*Real.cos (2*H*r*(x i-x j))) := by
    symm
    exact integral_finset_sum _ (fun j _=>hi i j)
  simp_rw [hh]
  rw [←integral_finset_sum _ (fun i _=>integrable_finset_sum _ (fun j _=>hi i j)),←integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioc
  intro r _
  dsimp only
  simp_rw [←Finset.mul_sum,hcos]
  ring

end
end Falconer
