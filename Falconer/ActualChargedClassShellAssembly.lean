import Falconer.ActualShellFiniteAssembly

open Set MeasureTheory
open scoped ENNReal BigOperators
namespace Falconer
noncomputable section

/-- Positive original class weights have exact weighted square
control. There is no loss proportional to the number of classes. -/
theorem enorm_weighted_sum_sq {I : Type*} (s : Finset I)
    (w : I→ℝ) (hw : ∀ i∈s, 0≤w i) (f : I→ℂ) :
    ‖∑ i∈s,(w i:ℂ)*f i‖ₑ^2 ≤ ENNReal.ofReal (∑ i∈s,w i)*
      ∑ i∈s,ENNReal.ofReal (w i)*‖f i‖ₑ^2 := by
  have hn : ‖∑ i∈s,(w i:ℂ)*f i‖≤∑ i∈s,w i*‖f i‖ := by
    refine (norm_sum_le _ _).trans_eq ?_
    apply Finset.sum_congr rfl
    intro i hi
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hw i hi)]
  have hCS := Finset.sum_mul_sq_le_sq_mul_sq s
    (fun i => Real.sqrt (w i)) (fun i => Real.sqrt (w i)*‖f i‖)
  have hs₁ : (∑ i∈s, Real.sqrt (w i)*(Real.sqrt (w i)*‖f i‖)) =
      ∑ i∈s,w i*‖f i‖ := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [← mul_assoc,← pow_two,Real.sq_sqrt (hw i hi)]
  have hs₂ : (∑ i∈s,(Real.sqrt (w i))^2)=∑ i∈s,w i := by
    exact Finset.sum_congr rfl (fun i hi => Real.sq_sqrt (hw i hi))
  have hs₃ : (∑ i∈s,(Real.sqrt (w i)*‖f i‖)^2)=∑ i∈s,w i*‖f i‖^2 := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [mul_pow,Real.sq_sqrt (hw i hi)]
  have H : ‖∑ i∈s,(w i:ℂ)*f i‖^2 ≤ (∑ i∈s,w i)*∑ i∈s,w i*‖f i‖^2 := by
    refine (pow_le_pow_left₀ (norm_nonneg _) hn 2).trans ?_
    rwa [hs₁,hs₂,hs₃] at hCS
  have H' := ENNReal.ofReal_le_ofReal H
  rw [ENNReal.ofReal_pow (norm_nonneg _),ofReal_norm_eq_enorm,
    ENNReal.ofReal_mul (Finset.sum_nonneg hw),
    ENNReal.ofReal_sum_of_nonneg (fun i hi => mul_nonneg (hw i hi) (sq_nonneg _))] at H'
  refine H'.trans_eq ?_
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  rw [ENNReal.ofReal_mul (hw i hi),ENNReal.ofReal_pow (norm_nonneg _),ofReal_norm_eq_enorm]

/-- Sum the actual class-weighted shell transforms after testing them,
without a loss in the class count, using their original weights. -/
theorem charged_weighted_shell_energy {I T : Type*} [MeasurableSpace T]
    (η : Measure T) (s : Finset I) (w : I→ℝ) (hw : ∀ i∈s, 0≤w i)
    (hmass : ∑ i∈s,w i≤1) (f : I→T→ℂ)
    (hf : ∀ i∈s, Measurable (f i)) (H : ℝ≥0∞)
    (hH : ∀ i∈s, (∫⁻ r,‖f i r‖ₑ^2∂η)≤H) :
    (∫⁻ r,‖∑ i∈s,(w i:ℂ)*f i r‖ₑ^2∂η)≤H := by
  have hp (r:T) : ‖∑ i∈s,(w i:ℂ)*f i r‖ₑ^2≤
      ∑ i∈s,ENNReal.ofReal (w i)*‖f i r‖ₑ^2 :=
    (enorm_weighted_sum_sq s w hw (fun i => f i r)).trans (by
      have Hm : ENNReal.ofReal (∑ i∈s,w i)≤1 := by simpa using ENNReal.ofReal_le_ofReal hmass
      exact (mul_le_mul_right' Hm _).trans_eq (one_mul _))
  refine (lintegral_mono hp).trans ?_
  rw [lintegral_finset_sum s (fun i hi => measurable_const.mul ((hf i hi).enorm.pow_const _))]
  simp_rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  calc
    _ ≤ ∑ i∈s,ENNReal.ofReal (w i)*H := Finset.sum_le_sum fun i hi => mul_le_mul_left' (hH i hi) _
    _ = (ENNReal.ofReal (∑ i∈s,w i))*H := by
      rw [ENNReal.ofReal_sum_of_nonneg hw,Finset.sum_mul]
    _ ≤ H := by
      have Hm : ENNReal.ofReal (∑ i∈s,w i)≤1 := by simpa using ENNReal.ofReal_le_ofReal hmass
      exact (mul_le_mul_right' Hm _).trans_eq (one_mul _)

/-- An original rectangle decomposition costs at most its squared
number of terms. Original class-pair weights then sum to at most one,
so the cost is not multiplied by an additional class count. -/
theorem charged_class_rectangle_shell_energy
    {I J T : Type*} [MeasurableSpace T]
    (η : Measure T) (s : Finset I) (rect : I→Finset J) (w : I→ℝ)
    (hw : ∀ i∈s, 0≤w i) (hmass : ∑ i∈s,w i≤1)
    (f : I→J→T→ℂ) (hf : ∀ i∈s, ∀ j∈rect i, Measurable (f i j))
    (K : ℕ) (H : ℝ≥0∞) (hK : ∀ i∈s,(rect i).card≤K)
    (hH : ∀ i∈s, ∀ j∈rect i,(∫⁻ r,‖f i j r‖ₑ^2∂η)≤H) :
    (∫⁻ r, ‖∑ i∈s,(w i:ℂ)*(∑ j∈rect i,f i j r)‖ₑ^2∂η)≤(K:ℝ≥0∞)^2*H := by
  apply charged_weighted_shell_energy η s w hw hmass (fun i r => ∑ j∈rect i,f i j r)
    (fun i hi => Finset.measurable_sum _ (hf i hi))
  intro i hi
  refine (lintegral_mono (fun r => enorm_sum_sq_le_card (s:=rect i) (fun j => f i j r))).trans ?_
  rw [lintegral_const_mul' _ _ (by simp),
    lintegral_finset_sum (rect i) (fun j hj => ((hf i hi j hj).enorm.pow_const _))]
  calc
    _ ≤ ((rect i).card:ℝ≥0∞)*∑ j∈rect i,H := mul_le_mul_left' (Finset.sum_le_sum (hH i hi)) _
    _ = ((rect i).card:ℝ≥0∞)^2*H := by simp [nsmul_eq_mul,pow_two,mul_assoc]
    _ ≤ _ := by gcongr; exact_mod_cast hK i hi
end
end Falconer
