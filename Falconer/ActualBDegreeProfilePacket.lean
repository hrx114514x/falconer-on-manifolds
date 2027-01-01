import Falconer.ActualSuffixCanonicalMixedTests
import Falconer.ActualBDegreeBudgets
import Falconer.IntervalPotentialPayment
open Set
namespace Falconer
noncomputable section

/-- Larger interval costs dominate its terminal subinterval costs,
the exact original profile k(a,p) used by both degree directions. -/
theorem actualProfileCost_left_mono (A : ℕ→ℝ) {a g p : ℕ} (ha : a≤g) (hg : g≤p) :
    profileIntervalCost A p g p≤profileIntervalCost A p a p := by
  obtain ⟨m,hm,he⟩ := depthMinimumValue_spec A (ha.trans hg)
  obtain ⟨j,hj,hj'⟩ := depthMinimumValue_spec A hg
  have h := hm.2.2 j (ha.trans hj.1) hj.2.1
  unfold profileIntervalCost
  rw [he,hj']
  linarith only [h]

/-- Actual original row or column degree payment with the canonical
profile threshold, rounded integer count, genuine parent group and
lattice tolerance. The same terminal k(a,p) controls either side. -/
theorem actualB_degree_profile_packet (A : ℕ→ℝ) (d s a g p loss k : ℕ)
    {R σ base : ℝ} (hR : 1≤R) (hσ : 0≤σ) (hZpow : R^σ=(2:ℝ)^s) (hs : 0<s)
    (ha : a≤g) (hg : g≤p) (hga : g-a≤2*s) (hbase : 0<base)
    (hC : (16/base+3)^d≤R^σ)
    (hk : ((2*k+1:ℕ):ℝ)^d≤(16/base+3)^d*(R^σ)^(30*d)) :
    (((2^(d*(g-a))*actualParallelThreshold R σ loss (fun g p=>profileIntervalCost A p g p) g p)*
      (2*k+1)^d:ℕ):ℝ)≤
      R^(profileIntervalCost A p a p+σ*((2*d+30*d+loss+2:ℕ):ℝ)) := by
  have hZ : 2≤R^σ := by
    rw [hZpow]
    simpa using pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) (show 1≤s by omega)
  have hG : ((2^(d*(g-a)):ℕ):ℝ)≤(R^σ)^(2*d) := by
    push_cast
    rw [hZpow,←pow_mul]
    exact pow_le_pow_right₀ (by norm_num) (by nlinarith only [Nat.mul_le_mul_left d hga])
  have hH := actualParallelThreshold_bound hR hσ hZ loss (fun g p=>profileIntervalCost A p g p) g p
    (profileIntervalCost_nonneg A hg le_rfl)
  have hH' : (actualParallelThreshold R σ loss (fun g p=>profileIntervalCost A p g p) g p:ℝ)≤
      R^(profileIntervalCost A p a p)*(R^σ)^(loss+1) :=
    hH.trans (mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_exponent_le hR (actualProfileCost_left_mono A ha hg)) (by positivity))
  have HH := bCanonical_degree_budget hR hσ (show 0≤(16/base+3)^d by positivity) hC
    d d (loss+1) (2^(d*(g-a))) (actualParallelThreshold R σ loss (fun g p=>profileIntervalCost A p g p) g p)
    k hG hH' hk
  simpa only [Nat.add_assoc,show (1+1:ℕ)=2 by norm_num] using HH

/-- The finite reached-word cost in the actual direct theorem is
absorbed into one slack factor, with the fixed order displayed. -/
theorem actualB_reached_charge_bound {R σ Cword : ℝ}
    (hR : 1≤R) (hC : 0≤Cword) (mOrder l₁ l₂ : ℕ) (hl₁ : l₁≤ mOrder) (hl₂ : l₂≤ mOrder)
    (hPay : ((2:ℝ)^mOrder*(2:ℝ)^mOrder)^2*(Cword*Cword)^2≤R^σ) :
    ((2:ℝ)^l₁*(2:ℝ)^l₂)^2*(Cword*Cword)^2≤R^σ := by
  refine le_trans ?_ hPay
  have h₁ : (2:ℝ)^l₁≤(2:ℝ)^mOrder := pow_le_pow_right₀ (by norm_num) hl₁
  have h₂ : (2:ℝ)^l₂≤(2:ℝ)^mOrder := pow_le_pow_right₀ (by norm_num) hl₂
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) (mul_le_mul h₁ h₂ (by positivity) (by positivity)) 2) (by positivity)

/-- Actual cap-cardinality factor used in the canonical residual,
with no rounded count assumption: the explicit bound itself is
paid by a fixed polynomial in R. -/
theorem actualB_cap_residual_budget {R Z Y c C scale : ℝ} (d : ℕ)
    (hR : 1≤R) (hZ : 1≤Z) (hY : 0<Y) (hYR : Y≤R) (hc : 0<c) (hC : 0≤C)
    (hscale : 0≤scale) (hscaleR : scale≤R^d)
    (hfixed : C*(16/c+17)^(2*d)≤R) :
    C*scale*(16/(rejectionCapRadius Z Y c)+1)^(2*d)≤R^((3*d+1:ℕ):ℝ) := by
  have hz : 0<Z := zero_lt_one.trans_le hZ
  have hδ : 0<rejectionCapRadius Z Y c := rejectionCapRadius_pos hz hY hc
  have hδI : (rejectionCapRadius Z Y c)⁻¹≤c⁻¹+Y := by
    unfold rejectionCapRadius
    by_cases hh : c≤Z^10/Y
    · rw [min_eq_left hh]; linarith only [hY]
    · rw [min_eq_right (le_of_not_ge hh),inv_div]
      have hZ10 : 1≤Z^10 := one_le_pow₀ hZ
      have h := div_le_self hY.le hZ10
      linarith only [h,inv_pos.mpr hc]
  have hcap : 16/(rejectionCapRadius Z Y c)+1≤(16/c+17)*R := by
    rw [div_eq_mul_inv]
    have HH := mul_le_mul_of_nonneg_left hδI (by norm_num : (0:ℝ)≤16)
    calc
      _ ≤ 16*c⁻¹+16*Y+1 := by linarith only [HH]
      _ ≤ 16*c⁻¹+16*R+R := by linarith only [hYR,hR]
      _ ≤ (16*c⁻¹)*R+16*R+R := by
        have hh : 16*c⁻¹≤(16*c⁻¹)*R := le_mul_of_one_le_right (by positivity) hR
        linarith only [hh]
      _ = _ := by ring
  rw [Real.rpow_natCast]
  calc
    _ ≤ C*R^d*((16/c+17)*R)^(2*d) := by gcongr
    _ = (C*(16/c+17)^(2*d))*R^(3*d) := by
      rw [mul_pow,show 3*d=d+2*d by omega,pow_add]; ring
    _ ≤ R*R^(3*d) := mul_le_mul_of_nonneg_right hfixed (by positivity)
    _ = _ := by rw [pow_succ]; ring
end
end Falconer
