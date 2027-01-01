import Falconer.RenIntermediatePayments

namespace Falconer
noncomputable section

structure RenIntermediatePaymentsValid (p : RenIntermediatePayments) (x τ B : ℝ) where
  sep_pos : 0<p.sep
  sep_le_one : p.sep≤1
  ball_small : x*p.sep^τ≤(1/x)/4
  H_large : 8*(B+1)/p.sep≤(p.H:ℝ)
  H_ge_two : (2:ℝ)≤p.H
  Pair_ge_one : 1≤p.Pair
  M_ge_one : 1≤p.M
  W_nonneg : 0≤p.W
  C0_ge_one : 1≤p.C₀
  K_ge_one : 1≤p.K
  K_density : x^3*p.C₀*p.M≤p.K
  K_sum : p.W*x*Real.sqrt (x*p.C₀*p.M)≤p.K
  C1_ge_one : 1≤p.C₁
  rho_pos : 0<p.ρ
  rho_le_one : p.ρ≤1
  C2_pos : 0<p.C₂
  C3_pos : 0<p.C₃
  C4_pos : 0<p.C₄
  Cgood_ge_one : 1≤p.Cgood
  Cprofile_pos : 0<p.Cprofile

set_option maxHeartbeats 800000 in
theorem renIntermediatePayments_valid
    (d j : ℕ) (τ B x : ℝ) (hd : 0<d) (hτ : 0<τ) (hB : 1≤B) (hx : 2≤x) :
    RenIntermediatePaymentsValid (renIntermediatePayments d j τ B x) x τ B := by
  let p := renIntermediatePayments d j τ B x
  have hx0 : 0<x := by linarith
  have hx1 : 1≤x := by linarith
  have hB0 : 0≤B := by linarith
  have hSep : 0<p.sep := Real.rpow_pos_of_pos hx0 _
  have hSep1 : p.sep≤1 := Real.rpow_le_one_of_one_le_of_nonpos hx1 (div_nonpos_of_nonpos_of_nonneg (by norm_num) hτ.le)
  have hBall : x*p.sep^τ≤(1/x)/4 := by
    change x*(x^(-4/τ))^τ≤(1/x)/4
    rw [←Real.rpow_mul hx0.le,show -4/τ*τ= -(4:ℝ) by field_simp,Real.rpow_neg hx0.le]
    apply (le_div_iff₀ (by norm_num : (0:ℝ)<4)).mpr
    apply (le_div_iff₀ hx0).mpr
    field_simp [hx0.ne']
    rw [show x^(4:ℝ)=x^(4:ℕ) by simpa only [Nat.cast_ofNat] using Real.rpow_natCast x 4]
    apply (div_le_one (pow_pos hx0 4)).mpr
    have hxx : 4≤x^2 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_right hxx (sq_nonneg x)]
  have hH : 8*(B+1)/p.sep≤(p.H:ℝ) := (le_max_right _ _).trans (Nat.le_ceil _)
  have hH2 : (2:ℝ)≤p.H := (le_max_left _ _).trans (Nat.le_ceil _)
  have hd1 : (1:ℝ)≤d := by exact_mod_cast hd
  have hPair : 1≤p.Pair := by
    change 1≤(d:ℝ)*(35*7)^(d-1)*p.sep^(-((d-1:ℕ):ℝ))
    exact one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le hd1 (one_le_pow₀ (by norm_num)))
      (by simpa using Real.rpow_le_rpow_of_exponent_ge hSep hSep1 (show -((d-1:ℕ):ℝ)≤0 from neg_nonpos.mpr (Nat.cast_nonneg _)))
  have hM : 1≤p.M := by
    change 1≤(((2*p.H+1)^(d-1)*(2*p.H+1)^(d-1):ℕ):ℝ)
    exact_mod_cast (Nat.succ_le_of_lt (show 0<(2*p.H+1)^(d-1)*(2*p.H+1)^(d-1) by positivity))
  have hW : 0≤p.W := by change 0≤(((2*(2*p.H+2)+1)^(d-1):ℕ):ℝ); positivity
  have hC₀ : 1≤p.C₀ := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hx1) hPair
  have hC₀p : 0≤p.C₀ := by linarith
  have hMp : 0≤p.M := by linarith
  have hKdensity : x^3*p.C₀*p.M≤p.K := by
    change x^3*p.C₀*p.M≤1+x^3*p.C₀*p.M+p.W*x*(1+x*p.C₀*p.M)
    linarith [show 0≤p.W*x*(1+x*p.C₀*p.M) by positivity]
  have hK : 1≤p.K := (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hx1) hC₀) hM).trans hKdensity
  have hKsum : p.W*x*Real.sqrt (x*p.C₀*p.M)≤p.K := by
    have ht : 0≤x*p.C₀*p.M := by positivity
    have hh : Real.sqrt (x*p.C₀*p.M)≤1+x*p.C₀*p.M := by
      nlinarith [Real.sq_sqrt ht,sq_nonneg (Real.sqrt (x*p.C₀*p.M)-1),Real.sqrt_nonneg (x*p.C₀*p.M)]
    change p.W*x*Real.sqrt (x*p.C₀*p.M)≤1+x^3*p.C₀*p.M+p.W*x*(1+x*p.C₀*p.M)
    linarith [mul_le_mul_of_nonneg_left hh (show 0≤p.W*x by positivity),show 0≤x^3*p.C₀*p.M by positivity]
  have hC₁ : 1≤p.C₁ := by
    change 1≤x*p.C₀*p.M*(16*((2:ℝ)^d*p.K)^2)
    exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le hx1 hC₀) hM)
      (one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ (one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) hK)))
  have hρ : 0<p.ρ := by change 0<1/(p.C₁*x^2); positivity
  have hρ1 : p.ρ≤1 := by
    change 1/(p.C₁*x^2)≤1
    exact (div_le_one (by positivity)).mpr (one_le_mul_of_one_le_of_one_le hC₁ (one_le_pow₀ hx1))
  have hD : 0<renSliceDilationCost d p.H := by unfold renSliceDilationCost; positivity
  have hC₂ : 0<p.C₂ := by change 0<2*p.C₀*x*(3:ℝ)^d*renSliceDilationCost d p.H/p.ρ^2; positivity
  have hC₃ : 0<p.C₃ := by
    change 0<renSliceDilationCost d p.H*((2:ℝ)^d*4096*((2:ℝ)^d*p.K)^8)*((d:ℝ)+1)^d*x
    positivity
  have hRuzsa : 0<renSliceRuzsaCost d := by unfold renSliceRuzsaCost; positivity
  have hD0 : 0<renSliceDilationCost d 0 := by unfold renSliceDilationCost; positivity
  have hD' : 0<renSliceDilationCost d (p.H^2) := by unfold renSliceDilationCost; positivity
  have hC₄ : 0<p.C₄ := by
    change 0<renSliceRuzsaCost d^8*(renSliceDilationCost d p.H)^3*renSliceDilationCost d 0^4*p.C₃^9*p.C₂^8
    positivity
  have hCgood : 1≤p.Cgood := by
    change 1≤1+(p.H:ℝ)^2+renSliceRuzsaCost d*p.C₄^2*(p.C₁*x*(3:ℝ)^d*renSliceDilationCost d p.H)^2+
      renSliceRuzsaCost d^3*renSliceDilationCost d (p.H^2)*p.C₄^4*(p.C₁*x*(3:ℝ)^d*renSliceDilationCost d p.H)^4
    linarith [show 0≤(p.H:ℝ)^2 by positivity,
      show 0≤renSliceRuzsaCost d*p.C₄^2*(p.C₁*x*(3:ℝ)^d*renSliceDilationCost d p.H)^2 by positivity,
      show 0≤renSliceRuzsaCost d^3*renSliceDilationCost d (p.H^2)*p.C₄^4*(p.C₁*x*(3:ℝ)^d*renSliceDilationCost d p.H)^4 by positivity]
  have hCprofile : 0<p.Cprofile := by
    change 0<x*(4*x/p.ρ^2)*(2*max 1 ((2*B)^3/(p.sep*p.sep)))^τ
    positivity
  exact ⟨hSep,hSep1,hBall,hH,hH2,hPair,hM,hW,hC₀,hK,hKdensity,hKsum,hC₁,hρ,hρ1,hC₂,hC₃,hC₄,hCgood,hCprofile⟩

end
end Falconer
