import Falconer.ActualInverseSymbolScale
import Falconer.ActualBCanonicalNumbers
open Set
namespace Falconer
noncomputable section
/-- The actual joint B angular scale also contracts A's inverse
stationary expansion in the high step. This pays the cap-scale and
variable-phase derivative terms in addition to the original mask
scale, allowing the same W in the actual common-phase A+B rule. -/
theorem inverse_joint_symbol_actual_high {Z X Y L c W Aw d₀ : ℝ}
    (hZ : 1≤Z) (hX : 0<X) (hY : 0<Y) (hXY20 : Z^20≤X*Y)
    (hYX : Y≤X*Z^2) (hL : 0≤L) (hLX : L^2≤(X*Y)*Z^2)
    (hc : 0<c) (hW : 0≤W) (hAw : 0≤Aw)
    (hWb : W≤Aw*(1+rejectionSymbolBudget Z L+(rejectionCapRadius Z Y c)⁻¹+Y/Z^30))
    (hd₀ : 0<d₀) (hPay : 8*Aw^2*(5+2*c⁻¹^2)≤d₀*Z^2) :
    W^2/((X*Y/2)*d₀)≤1/Z^16 := by
  have hz : 0<Z := zero_lt_one.trans_le hZ
  have hXY : 0<X*Y := mul_pos hX hY
  have hden : Z^18≤X*Y := (pow_le_pow_right₀ hZ (by norm_num : 18≤20)).trans hXY20
  have h₁ : 1/(X*Y)≤1/Z^18 := one_div_le_one_div_of_le (by positivity) hden
  have hsym := inverse_symbol_budget_contraction hZ hXY20 hL hLX
  have hcap : (rejectionCapRadius Z Y c)⁻¹≤c⁻¹+Y/Z^10 := by
    unfold rejectionCapRadius
    by_cases h : c≤Z^10/Y
    · rw [min_eq_left h]
      exact le_add_of_nonneg_right (by positivity)
    · rw [min_eq_right (le_of_not_ge h),inv_div]
      exact le_add_of_nonneg_left (by positivity)
  have hcap0 : 0≤(rejectionCapRadius Z Y c)⁻¹ :=
    inv_nonneg.mpr (rejectionCapRadius_pos hz hY hc).le
  have hcapA : c⁻¹^2/(X*Y)≤c⁻¹^2*(1/Z^18) := by
    rw [div_eq_mul_inv,←one_div (X*Y)]
    exact mul_le_mul_of_nonneg_left h₁ (by positivity)
  have hcapB : (Y/Z^10)^2/(X*Y)≤1/Z^18 := by
    apply (div_le_div_iff₀ hXY (by positivity : 0<Z^18)).mpr
    have hh := mul_le_mul_of_nonneg_right hYX hY.le
    calc
      _ = Y^2/Z^2 := by field_simp; ring
      _ ≤ (X*Z^2*Y)/Z^2 := div_le_div_of_nonneg_right (by simpa [pow_two] using hh) (by positivity)
      _ = 1*(X*Y) := by field_simp; ring
  have hcapsq : (rejectionCapRadius Z Y c)⁻¹^2/(X*Y)≤(2*c⁻¹^2+2)/Z^18 := by
    refine (div_le_div_of_nonneg_right (pow_le_pow_left₀ hcap0 hcap 2) hXY.le).trans ?_
    have hs : (c⁻¹+Y/Z^10)^2≤2*c⁻¹^2+2*(Y/Z^10)^2 := by nlinarith only [sq_nonneg (c⁻¹-Y/Z^10)]
    refine (div_le_div_of_nonneg_right hs hXY.le).trans ?_
    rw [add_div,mul_div_assoc,mul_div_assoc]
    calc
      _ ≤ 2*(c⁻¹^2*(1/Z^18))+2*(1/Z^18) :=
        add_le_add (mul_le_mul_of_nonneg_left hcapA (by norm_num)) (mul_le_mul_of_nonneg_left hcapB (by norm_num))
      _ = _ := by ring
  have hder : (Y/Z^30)^2/(X*Y)≤1/Z^18 := by
    have hh : Y/Z^30≤Y/Z^10 := div_le_div_of_nonneg_left hY.le (by positivity)
      (pow_le_pow_right₀ hZ (by norm_num))
    exact (div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) hh 2) hXY.le).trans hcapB
  let W₀ := 1+rejectionSymbolBudget Z L+(rejectionCapRadius Z Y c)⁻¹+Y/Z^30
  have hW₀ : W₀^2≤4*(1+(rejectionSymbolBudget Z L)^2+(rejectionCapRadius Z Y c)⁻¹^2+(Y/Z^30)^2) := by
    dsimp [W₀]
    nlinarith only [sq_nonneg (1-rejectionSymbolBudget Z L),sq_nonneg (1-(rejectionCapRadius Z Y c)⁻¹),
      sq_nonneg (1-Y/Z^30),sq_nonneg (rejectionSymbolBudget Z L-(rejectionCapRadius Z Y c)⁻¹),
      sq_nonneg (rejectionSymbolBudget Z L-Y/Z^30),sq_nonneg ((rejectionCapRadius Z Y c)⁻¹-Y/Z^30)]
  have hjoint : W₀^2/(X*Y)≤(4*(5+2*c⁻¹^2))/Z^18 := by
    refine (div_le_div_of_nonneg_right hW₀ hXY.le).trans ?_
    rw [mul_div_assoc,add_div,add_div,add_div]
    calc
      _ ≤ 4*(1/Z^18+1/Z^18+(2*c⁻¹^2+2)/Z^18+1/Z^18) :=
        mul_le_mul_of_nonneg_left (add_le_add (add_le_add (add_le_add h₁ hsym) hcapsq) hder) (by norm_num)
      _ = _ := by ring
  have hW' : W^2/(X*Y)≤Aw^2*((4*(5+2*c⁻¹^2))/Z^18) := by
    calc
      _ ≤ (Aw*W₀)^2/(X*Y) := div_le_div_of_nonneg_right (pow_le_pow_left₀ hW hWb _) hXY.le
      _ = Aw^2*(W₀^2/(X*Y)) := by rw [mul_pow,mul_div_assoc]
      _ ≤ _ := mul_le_mul_of_nonneg_left hjoint (sq_nonneg _)
  calc
    _ = (2/d₀)*(W^2/(X*Y)) := by field_simp; ring
    _ ≤ (2/d₀)*(Aw^2*((4*(5+2*c⁻¹^2))/Z^18)) := mul_le_mul_of_nonneg_left hW' (by positivity)
    _ = (8*Aw^2*(5+2*c⁻¹^2))/d₀/Z^18 := by ring
    _ ≤ (d₀*Z^2)/d₀/Z^18 := div_le_div_of_nonneg_right (div_le_div_of_nonneg_right hPay hd₀.le) (by positivity)
    _ = _ := by field_simp; ring
end
end Falconer
