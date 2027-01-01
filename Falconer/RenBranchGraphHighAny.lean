import Falconer.RenBranchGraphHighStage
import Falconer.RenBranchGraphThin
import Falconer.RenBranchThinnedNumerical

namespace Falconer
noncomputable section
open Classical Finset Set
variable {d : ℕ}
local notation "Euc" => EuclideanSpace ℝ (Fin d)
namespace RenBranchGraphState

set_option maxHeartbeats 900000 in
/-- Actual high interval above codimension one is first thinned as
an original weighted branch subtree, then the ordinary regular
relative gain applies at the exact slope d−1. The original degree
and tube family (hence gain ratio) are unchanged. The same formula
also covers slopes already at most d−1. -/
theorem regular_gain_any_high_slope
    (basis : OrthonormalBasis (Fin d) ℝ Euc)
    (G : Finset (Fin d→ℤ)) (T m k : ℕ) (hT : 0 < T) (hd : 1 < d) (q κ : ℝ)
    (br : ℕ→ℕ)
    (hbr : ∀ i < m,∀ z∈G.image (renBranchAddr T (i+1)),
      2^(br i)  ≤  (renBranchDescendants G T i (i+1) z).card ∧
      (renBranchDescendants G T i (i+1) z).card  ≤  2^(br i+1))
    (X : RenBranchGraphState d) (hX : X.Valid basis G T m (k+1) q κ)
    (s E : ℝ) (hs : 0 ≤ s) (hsd : s ≤ (d:ℝ)) (hE : 0 ≤ E)
    (hlin : ∀ i,m-X.hi ≤ i → i ≤ m-X.lo →
      |renBranchForwardPath br m T i-renBranchForwardPath br m T (m-X.hi)-s*((i:ℝ)-(m-X.hi:ℕ))| ≤ E)
    (n N₀ : ℕ) (hn : T*(X.hi-X.lo)=2*n) (hN : N₀ ≤ n)
    (B C e : ℝ) (hB : X.B ≤ B) (hC : X.C ≤ C)
    (H : renGraphRegularRelative basis k B C q (min s ((d:ℝ)-1)) κ e N₀)
    (hKp : X.Kp*(2:ℝ)^(X.hi-X.lo)*
      ((4:ℝ)^d*(2:ℝ)^(X.hi-X.lo)*(2:ℝ)^((E+((X.hi-X.lo:ℕ):ℝ)/T)*T+(d:ℝ)*T)) ≤ renDepthRadius n^(-e))
    (hKr : (2:ℝ)^(T*d+(X.hi-X.lo))*(2:ℝ)^((E+((X.hi-X.lo:ℕ):ℝ)/T)*T) ≤ renDepthRadius n^(-e))
    (hKt : X.Kt ≤ renDepthRadius n^(-e)) :
    renDepthRadius n^(-2*q-e) < X.ratio := by
  let a := X.lo
  let b := X.hi
  let ℓ := b-a
  let E' := E+((ℓ:ℕ):ℝ)/T
  have hT' : 0 < (T:ℝ) := by exact_mod_cast hT
  have hE' : E ≤ E' := by unfold E'; exact le_add_of_nonneg_right (by positivity)
  have hE'0 : 0 ≤ E' := hE.trans hE'
  have hXlo : X.lo ≤ X.hi := hX.1
  have hXhi : X.hi ≤ m := hX.2.1
  have hXKp : 1 ≤ X.Kp := hX.2.2.2.2.1
  by_cases hs' : s ≤ (d:ℝ)-1
  · rw [min_eq_left hs'] at H
    have hp (i) (hlo : m-X.hi ≤ i) (hhi : i ≤ m-X.lo) := (abs_le.mp (hlin i hlo hhi)).1
    have hu (i) (hlo : m-X.hi ≤ i) (hhi : i ≤ m-X.lo) := (abs_le.mp (hlin i hlo hhi)).2
    apply regular_gain_of_forward basis G T m k hT q κ br hbr X hX s E hs hE
      (fun i h1 h2=>by linarith only [hp i h1 h2]) (fun i h1 h2=>by linarith only [hu i h1 h2])
      n N₀ hn hN B C e hB hC H _ _ hKt
    · apply le_trans _ hKp
      have hPow : (2:ℝ)^(E*T+s*T) ≤ (2:ℝ)^(E'*T+(d:ℝ)*T) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (add_le_add (mul_le_mul_of_nonneg_right hE' hT'.le) (mul_le_mul_of_nonneg_right hsd hT'.le))
      have hK : X.Kp ≤ X.Kp*(2:ℝ)^ℓ := by
        have hh : 1 ≤ (2:ℝ)^ℓ := one_le_pow₀ (by norm_num)
        simpa using mul_le_mul_of_nonneg_left hh (by linarith : 0 ≤ X.Kp)
      exact mul_le_mul hK (mul_le_mul_of_nonneg_left hPow (by positivity)) (by positivity) (by positivity)
    · apply le_trans _ hKr
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (by norm_num) (mul_le_mul_of_nonneg_right hE' hT'.le)) (by positivity)
  · have hs'' : (d:ℝ)-1 < s := lt_of_not_ge hs'
    rw [min_eq_right hs''.le] at H
    let A := m-b
    let B' := m-a
    have hAB : A ≤ B' := Nat.sub_le_sub_left hXlo _
    have hBm : B' ≤ m := Nat.sub_le _ _
    have hBA : B'-A=ℓ := by unfold A B' ℓ a b; omega
    let red := renBranchThinnedExponent br (((d:ℝ)-1)/s)
    obtain ⟨_,_,hred,hnew⟩ := renBranchThinned_codim_one br m T A B' d hd hs'' hE hT hAB hBm hlin
    obtain ⟨G',Y,hY,hYlo,hYhi,hYparent,hYP,hYS,hYF,hYD,hYB,hYC,hYKt,hYKp,hYbr,hYratio⟩ :=
      thin_actual basis G T m (k+1) q κ br red hbr (fun i _=>hred i) X hX
    let br' := fun i=>red (a+i)
    have hlinY (i) (h1 : ℓ-Y.hi ≤ i) (h2 : i ≤ ℓ-Y.lo) :
      |renBranchForwardPath br' ℓ T i-renBranchForwardPath br' ℓ T (ℓ-Y.hi)-((d:ℝ)-1)*((i:ℝ)-(ℓ-Y.hi:ℕ))| ≤ E' := by
      have hYhi' : Y.hi=ℓ := hYhi
      simp only [hYlo,hYhi',Nat.sub_self,Nat.sub_zero] at h1 h2 ⊢
      rw [renBranchForwardPath_zero,Nat.cast_zero,sub_zero,sub_zero]
      have hloc := renBranchForwardPath_reindex_local red m T a b i hXlo hXhi h2 hT
      rw [hloc]
      have hAi : A ≤ A+i := Nat.le_add_right _ _
      have hiB : A+i ≤ B' := by omega
      have hh := hnew (A+i) hAi hiB
      push_cast at hh
      rw [show ((A:ℝ)+i-(A:ℝ))=i by ring,hBA] at hh
      exact hh
    have hds : 0 ≤ (d:ℝ)-1 := by
      have h : (1:ℝ) < d := by exact_mod_cast hd
      linarith
    have hp (i) (h1 : ℓ-Y.hi ≤ i) (h2 : i ≤ ℓ-Y.lo) := (abs_le.mp (hlinY i h1 h2)).1
    have hu (i) (h1 : ℓ-Y.hi ≤ i) (h2 : i ≤ ℓ-Y.lo) := (abs_le.mp (hlinY i h1 h2)).2
    rw [←hYratio]
    apply regular_gain_of_forward basis G' T ℓ k hT q κ br' hYbr Y hY ((d:ℝ)-1) E' hds hE'0
      (fun i h1 h2=>by linarith only [hp i h1 h2]) (fun i h1 h2=>by linarith only [hu i h1 h2])
      n N₀ (by rw [hYlo,hYhi,Nat.sub_zero]; exact hn) hN B C e (by rwa [hYB]) (by rwa [hYC]) H _ _ (by rwa [hYKt])
    · rw [hYKp,hYlo,hYhi,Nat.sub_zero]
      apply le_trans _ hKp
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith [show 0 ≤ (T:ℝ) by positivity])) (by positivity)) (by positivity)
    · rw [hYlo,hYhi,Nat.sub_zero]
      exact hKr

end RenBranchGraphState
end
end Falconer
