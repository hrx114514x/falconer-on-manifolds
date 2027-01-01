import Falconer.ActualBScaleBudget
open Set
namespace Falconer
noncomputable section

/-- Actual retained row/column degrees: exact original parent-group
count, original full parallel threshold and true lattice tolerance.
Every loss is displayed as a power of the slack Z=R^σ. -/
theorem bCanonical_degree_budget {R σ b C : ℝ}
    (hR : 1≤R) (hσ : 0≤σ) (hC : 0≤C) (hCZ : C≤R^σ)
    (d d' l G H k : ℕ)
    (hG : (G:ℝ)≤(R^σ)^(2*d))
    (hH : (H:ℝ)≤R^b*(R^σ)^l)
    (hk : ((2*k+1:ℕ):ℝ)^d'≤C*(R^σ)^(30*d')) :
    (((G*H)*(2*k+1)^d':ℕ):ℝ)≤R^(b+σ*((2*d+30*d'+l+1:ℕ):ℝ)) := by
  push_cast
  push_cast at hk
  have hRp : 0<R := by linarith
  let Z := R^σ
  have hZ : 0<Z := by dsimp [Z]; positivity
  calc
    _ ≤ Z^(2*d)*(R^b*Z^l)*(C*Z^(30*d')) := by
      gcongr
    _ ≤ Z^(2*d)*(R^b*Z^l)*(Z*Z^(30*d')) := by gcongr
    _ = R^b*Z^(2*d+30*d'+l+1) := by
      simp only [pow_add,pow_one]
      ring
    _ = _ := by
      dsimp [Z]
      rw [←Real.rpow_mul_natCast hRp.le,←Real.rpow_add hRp]
      push_cast
      ring

/-- The number of cap pairs remains polynomial in the global
separation scale even on the capped branch of the aperture. -/
theorem bCanonical_cap_loss {Z Y c R K : ℝ} (d : ℕ)
    (hZ : 1≤Z) (hY : 0<Y) (hc : 0<c) (hR : 1≤R) (hYR : Y≤R)
    (hK : 0≤K) (N : ℕ)
    (hN : (N:ℝ)≤(16/(rejectionCapRadius Z Y c)+1)^(2*d))
    {scale : ℝ} (hscale : 0≤scale) (hscaleR : scale≤R^d) :
    K*scale*(N:ℝ)≤(K*(16/c+17)^(2*d))*R^(3*d) := by
  have hz : 0<Z := by linarith
  have hδ : 0<rejectionCapRadius Z Y c := rejectionCapRadius_pos hz hY hc
  have hδI : (rejectionCapRadius Z Y c)⁻¹≤c⁻¹+Y := by
    unfold rejectionCapRadius
    by_cases hh : c≤Z^10/Y
    · rw [min_eq_left hh]
      linarith
    · rw [min_eq_right (le_of_not_ge hh),inv_div]
      have hZ10 : 1≤Z^10 := one_le_pow₀ hZ
      have h := (div_le_self hY.le hZ10)
      linarith [inv_pos.mpr hc]
  have hcap : 16/(rejectionCapRadius Z Y c)+1≤(16/c+17)*R := by
    rw [div_eq_mul_inv]
    have H₁ : 0≤16/c := by positivity
    have H₂ := mul_le_mul_of_nonneg_left hδI (by norm_num : (0:ℝ)≤16)
    have H₃ := mul_le_mul_of_nonneg_left hYR (by norm_num : (0:ℝ)≤16)
    have H₄ := mul_le_mul_of_nonneg_left hR H₁
    have H₅ : 16*c⁻¹=16/c := by rw [div_eq_mul_inv]
    have H₂' : 16*(rejectionCapRadius Z Y c)⁻¹ ≤ 16/c+16*Y := by linarith
    nlinarith
  have hN' : (N:ℝ)≤(16/c+17)^(2*d)*R^(2*d) := by
    refine hN.trans ((pow_le_pow_left₀ (by positivity) hcap _).trans_eq ?_)
    rw [mul_pow]
  calc
    _ ≤ K*R^d*((16/c+17)^(2*d)*R^(2*d)) := by gcongr
    _ = _ := by
      rw [show 3*d=d+2*d by omega,pow_add]
      ring

/-- Actual occupied rows are the product of the two original
occupied child-prefix lists. -/
theorem bCanonical_occupied_pair_count {R I₁ I₂ l₁ l₂ : ℝ}
    (hR : 1≤R) (n₁ n₂ : ℕ)
    (h₁ : (n₁:ℝ)≤R^(I₁+l₁)) (h₂ : (n₂:ℝ)≤R^(I₂+l₂)) :
    ((n₁*n₂:ℕ):ℝ)≤R^(I₁+I₂+(l₁+l₂)) := by
  push_cast
  refine (mul_le_mul h₁ h₂ (by positivity) (by positivity)).trans_eq ?_
  rw [←Real.rpow_add (zero_lt_one.trans_le hR)]
  congr 1
  ring

end
end Falconer
