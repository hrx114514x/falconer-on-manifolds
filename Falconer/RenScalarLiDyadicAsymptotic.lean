import Falconer.RenScalarLiBudgetScale

namespace Falconer
noncomputable section
open Filter
open scoped Topology
open Classical

/-- Uniform small-scale domination with an arbitrary fixed coefficient,
on the actual dyadic scales used by scalar Fourier collision estimates. -/
theorem renLiDyadic_power_eventually (C p q : ℝ) (hpq : q<p) :
    ∀ᶠ n : ℕ in atTop, C*(renDyadicWeightFloor n)^p <
      (renDyadicWeightFloor n)^q := by
  have Ht : Tendsto (fun n : ℕ => (2:ℝ)^n) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  have H := (tendsto_rpow_atTop (sub_pos.mpr hpq)).comp Ht
  filter_upwards [H.eventually (eventually_gt_atTop C)] with n hn
  have hh := renDyadicWeightFloor_pos n
  change C < ((2:ℝ)^n)^(p-q) at hn
  have he : ((2:ℝ)^n)^(p-q)=(renDyadicWeightFloor n)^(q-p) := by
    unfold renDyadicWeightFloor
    rw [Real.inv_rpow (by positivity), ←Real.rpow_neg (by positivity)]
    congr 1
    ring
  rw [he] at hn
  have hh' := mul_lt_mul_of_pos_right hn (Real.rpow_pos_of_pos hh p)
  rw [←Real.rpow_add hh] at hh'
  convert hh' using 2
  ring

theorem renLiDyadic_index_eventually {a : ℝ} (ha : 0<a) :
    ∀ᶠ n : ℕ in atTop, ((3*n+1:ℕ):ℝ)≤(renDyadicWeightFloor n)^(-a) := by
  have Hbase : 1<(2:ℝ)^a := Real.one_lt_rpow (by norm_num) ha
  have H := tendsto_pow_const_div_const_pow_of_one_lt 1 Hbase
  filter_upwards [H.eventually (gt_mem_nhds (show (0:ℝ)<1/4 by norm_num)),
    eventually_ge_atTop (1:ℕ)] with n hn hn1
  have he : (renDyadicWeightFloor n)^(-a)=((2:ℝ)^a)^n := by
    unfold renDyadicWeightFloor
    rw [Real.inv_rpow (by positivity), Real.rpow_neg (by positivity), inv_inv,
      ←Real.rpow_natCast_mul (by norm_num : (0:ℝ)≤2), mul_comm,
      Real.rpow_mul_natCast (by norm_num : (0:ℝ)≤2)]
  rw [he]
  change (n:ℝ)^1 / ((2:ℝ)^a)^n < 1/4 at hn
  rw [pow_one,div_lt_iff₀ (by positivity)] at hn
  push_cast
  have hn1' : (1:ℝ)≤n := by exact_mod_cast hn1
  linarith

theorem renLiDyadic_floor_pow (n m : ℕ) :
    renDyadicWeightFloor (m*n)=(renDyadicWeightFloor n)^m := by
  unfold renDyadicWeightFloor
  rw [mul_comm m n,pow_mul,inv_pow]

theorem renLiDyadic_floor_le_one (n : ℕ) :
    renDyadicWeightFloor n≤1 := by
  unfold renDyadicWeightFloor
  exact (inv_le_one₀ (pow_pos (by norm_num : (0:ℝ)<2) n)).2 (one_le_pow₀ (by norm_num : (1:ℝ)≤2))

end
end Falconer
