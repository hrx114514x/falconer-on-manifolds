import Falconer.PlateStageTail

/-! Numerical scales for actual row widths. The fixed chart constants
are retained, not silently set equal to one. -/
namespace Falconer
noncomputable section
open scoped ENNReal Topology
open Filter

theorem plateScale_pos (j : ℕ) : 0 < plateScale j := by unfold plateScale; positivity

theorem plateScale_le_one (j : ℕ) : plateScale j ≤ 1 := by
  unfold plateScale
  rw [← Real.rpow_zero (2:ℝ)]
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (neg_nonpos.mpr (Nat.cast_nonneg j))

theorem plateScale_rpow_eq (j : ℕ) (p : ℝ) :
    (plateScale j)^p = ((2:ℝ)^(-p))^j := by
  unfold plateScale
  rw [← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2),
      ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2)]
  congr 1
  ring

theorem plateScale_eventual_small {p C : ℝ} (hp : 0 < p) :
    ∀ᶠ j : ℕ in atTop, C*(plateScale j)^p ≤ (1:ℝ) := by
  have hq0 : 0 ≤ (2:ℝ)^(-p) := by positivity
  have hq1 : (2:ℝ)^(-p) < 1 := by
    rw [← Real.rpow_zero (2:ℝ)]
    exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (neg_lt_zero.mpr hp)
  have hT := (tendsto_const_nhds (x:=C)).mul (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1)
  simp only [mul_zero] at hT
  filter_upwards [hT.eventually_lt_const (zero_lt_one : (0:ℝ) < 1)] with j hj
  rw [plateScale_rpow_eq]
  exact hj.le

/-- Absorb fixed geometric constants by choosing sufficiently deep
stages. Both the actual whole-cell log band and normalized reverse
residual decay at the stage scale. -/
theorem plateActualLate_scales {B Lrad α : ℝ} (hB : 1 ≤ B) (hLrad : 0 ≤ Lrad)
    (hα : 0 < α) (hα1 : α ≤ 1) :
    ∀ᶠ j : ℕ in atTop,
      B*plateScale j ≤ 1 ∧
      Lrad*plateScale j + (B*plateScale j)^α ≤ plateScale (plateReverseDepth α j) := by
  filter_upwards [plateScale_eventual_small (C:=B) (p:=1) zero_lt_one,
    plateScale_eventual_small (C:=Lrad+B^α) (p:=α/2) (by positivity)] with j hb hc
  rw [Real.rpow_one] at hb
  refine ⟨hb,?_⟩
  have hscale : plateScale j ≤ (plateScale j)^α := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge
      (plateScale_pos j) (plateScale_le_one j) hα1
  have hh : Lrad*plateScale j + (B*plateScale j)^α ≤
      (Lrad+B^α)*(plateScale j)^α := by
    rw [Real.mul_rpow (by linarith : 0 ≤ B) (plateScale_pos j).le,add_mul]
    gcongr
  apply hh.trans (plate_reverse_scale_compare hα.le j ?_)
  have hpos : 0 < (plateScale j)^(α/2) := Real.rpow_pos_of_pos (plateScale_pos j) _
  have hv : ((2:ℝ)^(α*j/2))*(plateScale j)^(α/2) = 1 := by
    unfold plateScale
    rw [← Real.rpow_mul (by norm_num : (0:ℝ)≤2),← Real.rpow_add (by norm_num : (0:ℝ)<2)]
    rw [show α*(j:ℝ)/2 + -(j:ℝ)*(α/2) = 0 by ring,Real.rpow_zero]
  apply (mul_le_mul_right hpos).mp
  rwa [hv]

/-- Convert the actual square-root pair-gap payment to the numerical
late-stage power at any fixed positive band enlargement B. -/
theorem plateActualLate_gap_power (B C b p : ℝ)
    (hB : 0 < B) (hC : 0 ≤ C) (j J : ℕ)
    (hJ : (J:ℝ) ≤ (2:ℝ)^(b*j)) :
    (((J:ℝ≥0∞)*J*ENNReal.ofReal (C*(B*plateScale j)^p))^(1/(2:ℝ))) ≤
      ENNReal.ofReal ((C*B^p)^(1/(2:ℝ))*(plateScale j)^((p-2*b)/2)) := by
  have hJ' : (J:ℝ≥0∞) = ENNReal.ofReal (J:ℝ) := by simp
  have hs := plateScale_pos j
  rw [hJ',← ENNReal.ofReal_mul (by positivity : 0 ≤ (J:ℝ)),
      ← ENNReal.ofReal_mul (by positivity : 0 ≤ (J:ℝ)*(J:ℝ)),
      ENNReal.ofReal_rpow_of_nonneg (by positivity : 0 ≤ (J:ℝ)*(J:ℝ)*(C*(B*plateScale j)^p))
        (by norm_num : 0 ≤ (1/(2:ℝ)))]
  apply ENNReal.ofReal_le_ofReal
  rw [Real.mul_rpow (by positivity : 0 ≤ B) (plateScale_pos j).le]
  have hprod : (J:ℝ)*(J:ℝ)*(C*(B^p*(plateScale j)^p)) ≤
      C*B^p*(plateScale j)^(p-2*b) := by
    calc
      _ ≤ ((2:ℝ)^(b*j))*((2:ℝ)^(b*j))*(C*(B^p*(plateScale j)^p)) := by gcongr
      _ = C*B^p*(plateScale j)^(p-2*b) := by
        unfold plateScale
        rw [← Real.rpow_mul (by norm_num : (0:ℝ)≤2),← Real.rpow_mul (by norm_num : (0:ℝ)≤2)]
        calc
          _ = C*B^p*((2:ℝ)^(b*j)*(2:ℝ)^(b*j)*(2:ℝ)^(-(j:ℝ)*p)) := by ring
          _ = _ := by
            rw [← Real.rpow_add (by norm_num : (0:ℝ)<2),← Real.rpow_add (by norm_num : (0:ℝ)<2)]
            congr 2
            ring
  calc
    _ ≤ (C*B^p*(plateScale j)^(p-2*b))^(1/(2:ℝ)) :=
      Real.rpow_le_rpow (by positivity) hprod (by norm_num)
    _ = _ := by
      rw [Real.mul_rpow (by positivity : 0 ≤ C*B^p) (by positivity : 0 ≤ (plateScale j)^(p-2*b)),
        ← Real.rpow_mul (plateScale_pos j).le]
      congr 2
      ring

/-- At a late stage the actual two contributions have one positive
common geometric exponent. The earlier cap is not charged at the
finer stage's depth. -/
theorem plateActualLate_common_power {α b p B C : ℝ}
    (hα : 0 ≤ α) (hb : 0 ≤ b) (hB : 0 < B) (hC : 0 ≤ C)
    (j J : ℕ) (hJ : (J:ℝ) ≤ (2:ℝ)^(b*j)) :
    ENNReal.ofReal ((plateScale (plateReverseDepth α j))^b) +
        ((J:ℝ≥0∞)*J*ENNReal.ofReal (C*(B*plateScale j)^p))^(1/(2:ℝ)) ≤
      ENNReal.ofReal (((2:ℝ)^b+(C*B^p)^(1/(2:ℝ)))*
        (plateScale j)^(min (α*b/2) ((p-2*b)/2))) := by
  have hp := plateActualLate_gap_power B C b p hB hC j J hJ
  apply (add_le_add_left hp _).trans
  have hs := plateScale_pos j
  have ht := plateScale_pos (plateReverseDepth α j)
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have hc : 0 ≤ (C*B^p)^(1/(2:ℝ)) := by positivity
  simpa only [mul_zero,zero_mul,sub_zero] using
    (plate_late_stage_bound (a:=p) (d:=0) hα hb hc j (loss:=
      (plateScale (plateReverseDepth α j))^b+(C*B^p)^(1/(2:ℝ))*(plateScale j)^((p-2*b)/2)) (by simp))

end
end Falconer
