import Falconer.RenBranchGraphStructuredGain
import Falconer.RenBranchLocalCosts

namespace Falconer
noncomputable section
open Classical Finset Set
open scoped BigOperators
variable {d : ℕ}
namespace RenBranchGraphState

set_option maxHeartbeats 1000000 in
/-- Uniform actual stage cost payment, from explicit original chain
point/plate envelopes and upper width bounds. The physical scale
exponent uses only block depth, long interval fraction, high
near-linearity and global low-contact error. -/
theorem stageCost_of_prefactors
    (T m k L : ℕ) (q eHigh eLow η τ γ E : ℝ)
    (hT : 0 < T) (hEven : Even T) (hq : 0 ≤ q) (hqd : q ≤ (d:ℝ))
    (hη : 0 < η) (hτ : 0 < τ) (hγ : 0 ≤ γ) (hE : 0 ≤ E)
    (hHigh : 2*η ≤ eHigh) (hLow : η ≤ eLow) (hγsmall : γ ≤ η/4)
    (hblock : (L:ℝ)+3 ≤ η*τ*(T:ℝ)/4) (hElow : E ≤ η*τ*(m:ℝ)/4)
    (X : RenBranchGraphState d)
    (hXlo : X.lo ≤ X.hi) (hXhi : X.hi ≤ m) (hB0 : 0 ≤ X.B) (hC0 : 0 ≤ X.C)
    (hKp0 : 1 ≤ X.Kp) (hKt0 : 1 ≤ X.Kt)
    (hLong : τ*(m:ℝ) ≤ (X.hi:ℝ)-X.lo)
    (B C Kp Kt J H₀ : ℝ) (hB : X.B ≤ B) (hC : X.C ≤ C)
    (hKpInit : 1 ≤ Kp) (hKtInit : 1 ≤ Kt) (hJ : 1 ≤ J) (hH₀ : 1 ≤ H₀)
    (hKp : X.Kp ≤ Kp*(32*J^7*(2:ℝ)^m)^L)
    (hKt : X.Kt ≤ Kt*(H₀*J^4)^L)
    (hp : Kp*(32*J^7)^L*(4:ℝ)^d*(2:ℝ)^(d*T) ≤ renDepthRadius (T*m)^(-η*τ/4))
    (ht : Kt*(H₀*J^4)^L ≤ renDepthRadius (T*m)^(-η*τ/4))
    (hw : ((1+(T*m+1:ℕ)*2^q)*(4:ℝ)^q*(renGraphPairPlateCost d B C)^q)*
        (Kp*(32*J^7)^L*(4:ℝ)^d*(2:ℝ)^(d*T))*(Kt*(H₀*J^4)^L) ≤ renDepthRadius (T*m)^(-η*τ/4)) :
    stageCost X T q (γ*((X.hi-X.lo:ℕ):ℝ)) E eHigh eLow := by
  dsimp only [stageCost]
  let ℓ := X.hi-X.lo
  let N := T*ℓ
  let n := N/2
  let P := Kp*(32*J^7)^L*(4:ℝ)^d*(2:ℝ)^(d*T)
  let U := Kt*(H₀*J^4)^L
  let A := renGraphPairPlateCost d B C
  let W := ((1+(T*m+1:ℕ)*2^q)*(4:ℝ)^q*A^q)*P*U
  have hℓ : τ*(m:ℝ) ≤ (ℓ:ℝ) := by rwa [show (ℓ:ℝ)=(X.hi:ℝ)-X.lo by exact Nat.cast_sub hXlo]
  have hℓm : ℓ ≤ m := (Nat.sub_le _ _).trans hXhi
  have hT' : 0 < (T:ℝ) := by exact_mod_cast hT
  have hn : N=2*n := by
    obtain ⟨t,ht⟩ := hEven
    have he : T=2*t := by omega
    change T*ℓ=2*(T*ℓ/2)
    rw [he,mul_assoc,Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
  have hhalf : renDepthRadius N^(-η) ≤ renDepthRadius n^(-eHigh) := by
    rw [renDepthRadius_neg_rpow,renDepthRadius_neg_rpow]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    rw [hn,Nat.cast_mul,Nat.cast_ofNat]
    nlinarith [mul_le_mul_of_nonneg_right hHigh (Nat.cast_nonneg (α:=ℝ) n)]
  have hfull : renDepthRadius N^(-η) ≤ renDepthRadius N^(-eLow) :=
    Real.rpow_le_rpow_of_exponent_ge (renDepthRadius_pos _) (by unfold renDepthRadius; exact pow_le_one₀ (by norm_num) (by norm_num)) (neg_le_neg hLow)
  have hγE : γ*(ℓ:ℝ) ≤ η*(ℓ:ℝ)/4 := (mul_le_mul_of_nonneg_right hγsmall (Nat.cast_nonneg _)).trans_eq (by ring)
  have hEl : E ≤ η*(ℓ:ℝ)/4 := hElow.trans (by nlinarith [mul_le_mul_of_nonneg_left hℓ (show 0 ≤ η/4 by positivity)])
  have hPayHigh := renBranchLocal_explicit_exponent T m ℓ L η τ (γ*(ℓ:ℝ)) hT hη hτ hℓ hℓm hblock hγE P hp
  have hPayLow := renBranchLocal_explicit_exponent T m ℓ L η τ E hT hη hτ hℓ hℓm hblock hEl W hw
  have hPcost : X.Kp*(2:ℝ)^ℓ*((4:ℝ)^d*(2:ℝ)^ℓ*(2:ℝ)^((γ*(ℓ:ℝ)+(ℓ:ℝ)/T)*T+(d:ℝ)*T)) ≤
      P*(2:ℝ)^(L*m+3*ℓ)*(2:ℝ)^((γ*(ℓ:ℝ))*T) := by
    calc
      _  ≤  (Kp*(32*J^7*(2:ℝ)^m)^L)*(2:ℝ)^ℓ*
          ((4:ℝ)^d*(2:ℝ)^ℓ*(2:ℝ)^((γ*(ℓ:ℝ)+(ℓ:ℝ)/T)*T+(d:ℝ)*T)) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hKp (by positivity)) (by positivity)
      _ = _ := by
        unfold P
        rw [show (γ*(ℓ:ℝ)+(ℓ:ℝ)/T)*T+(d:ℝ)*T=γ*(ℓ:ℝ)*T+(ℓ:ℝ)+((d*T:ℕ):ℝ) by push_cast; field_simp [hT'.ne'] <;> ring,
          Real.rpow_add (by norm_num),Real.rpow_add (by norm_num),Real.rpow_natCast,Real.rpow_natCast,
          mul_pow,←pow_mul,pow_add,show 3*ℓ=ℓ+ℓ+ℓ by omega,pow_add,pow_add]
        ring
  refine ⟨hPcost.trans (hPayHigh.trans hhalf),?_,?_,?_⟩
  · apply le_trans _ (hPcost.trans (hPayHigh.trans hhalf))
    have h1 : 1 ≤ X.Kp*(2:ℝ)^ℓ*(4:ℝ)^d := one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le hKp0 (one_le_pow₀ (by norm_num))) (one_le_pow₀ (by norm_num))
    calc
      _ = (2:ℝ)^ℓ*(2:ℝ)^((γ*(ℓ:ℝ)+(ℓ:ℝ)/T)*T+(d:ℝ)*T) := by
        rw [Real.rpow_add (by norm_num),show (d:ℝ)*T=((T*d:ℕ):ℝ) by push_cast; ring,Real.rpow_natCast,pow_add]
        ring
      _  ≤  (X.Kp*(2:ℝ)^ℓ*(4:ℝ)^d)*((2:ℝ)^ℓ*(2:ℝ)^((γ*(ℓ:ℝ)+(ℓ:ℝ)/T)*T+(d:ℝ)*T)) := by
        simpa using mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ (2:ℝ)^ℓ*(2:ℝ)^((γ*(ℓ:ℝ)+(ℓ:ℝ)/T)*T+(d:ℝ)*T))
      _ = _ := by ring
  · apply hKt.trans (ht.trans _)
    apply le_trans _ hhalf
    rw [show -η*τ/4=-(η*τ/4) by ring,renDepthRadius_neg_rpow,renDepthRadius_neg_rpow]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    change η*τ/4*((T*m:ℕ):ℝ) ≤ η*((T*ℓ:ℕ):ℝ)
    push_cast
    have hh := mul_le_mul_of_nonneg_left hℓ (show 0 ≤ η*(T:ℝ)/4 by positivity)
    nlinarith [show 0 ≤ η*(T:ℝ)*ℓ by positivity]
  · apply le_trans _ (hPayLow.trans hfull)
    have hB' : 0 ≤ B := hB0.trans hB
    have hC' : 0 ≤ C := hC0.trans hC
    have hA : renGraphPairPlateCost d X.B X.C ≤ A := by unfold A renGraphPairPlateCost; gcongr
    have hAX0 : 0 ≤ renGraphPairPlateCost d X.B X.C := by unfold renGraphPairPlateCost; positivity
    have hA' : (renGraphPairPlateCost d X.B X.C)^q ≤ A^q :=
      Real.rpow_le_rpow (by unfold renGraphPairPlateCost; positivity) hA hq
    have hN : N ≤ T*m := Nat.mul_le_mul_left _ hℓm
    have hN' : ((N+1:ℕ):ℝ) ≤ (T*m+1:ℕ) := by exact_mod_cast Nat.add_le_add_right hN 1
    have hqPow : (2:ℝ)^(E*T+q*T) ≤ (2:ℝ)^(E*T+(d:ℝ)*T) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (add_le_add_left (mul_le_mul_of_nonneg_right hqd hT'.le) _)
    have hPweak : X.Kp*((4:ℝ)^d*(2:ℝ)^ℓ*(2:ℝ)^(E*T+q*T)) ≤ P*(2:ℝ)^(L*m+ℓ)*(2:ℝ)^(E*T) := by
      calc
        _  ≤  (Kp*(32*J^7*(2:ℝ)^m)^L)*((4:ℝ)^d*(2:ℝ)^ℓ*(2:ℝ)^(E*T+(d:ℝ)*T)) := by
          refine mul_le_mul hKp (mul_le_mul_of_nonneg_left hqPow (by positivity)) (by positivity) ?_
          exact (by linarith : 0 ≤ X.Kp).trans hKp
        _ = _ := by
          unfold P
          rw [Real.rpow_add (by norm_num),show (d:ℝ)*T=((d*T:ℕ):ℝ) by push_cast <;> ring,Real.rpow_natCast,mul_pow,←pow_mul,pow_add]
          ring
    have hU : 0 ≤ U := (by linarith : 0 ≤ X.Kt).trans hKt
    have hP : 0 ≤ P*(2:ℝ)^(L*m+ℓ)*(2:ℝ)^(E*T) := (by positivity : 0 ≤ X.Kp*((4:ℝ)^d*(2:ℝ)^ℓ*(2:ℝ)^(E*T+q*T))).trans hPweak
    calc
      _  ≤  (1+(T*m+1:ℕ)*2^q)*((P*(2:ℝ)^(L*m+ℓ)*(2:ℝ)^(E*T))*4^q)*(U*A^q) := by
        gcongr <;> positivity
      _ = W*(2:ℝ)^(L*m+ℓ)*(2:ℝ)^(E*T) := by unfold W; ring
      _  ≤  _ := by
        have hW : 0 ≤ W := by
          have hP0 : 0 ≤ P := by unfold P; positivity
          have hA0 : 0 ≤ A := by unfold A renGraphPairPlateCost; positivity
          unfold W
          positivity
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) (by omega)) hW)
          (Real.rpow_nonneg (by norm_num) _)

end RenBranchGraphState
end
end Falconer
