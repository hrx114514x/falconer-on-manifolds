import Falconer.RenBranchGraphWeak

namespace Falconer
noncomputable section
open Classical Finset Set
variable {d : ℕ}
local notation "Euc" => EuclideanSpace ℝ (Fin d)
namespace RenBranchGraphState

/-- The genuine long complementary original secant gives the weak
relative factor of q minus the chosen small loss. The cost is
explicitly measured at the true physical interval scale. -/
theorem weak_gain_of_forward
    (basis : OrthonormalBasis (Fin d) ℝ Euc)
    (G : Finset (Fin d→ℤ)) (T m rank : ℕ) (q κ : ℝ) (hT : 0 < T)
    (hq : 0 ≤ q) (hqd : q < (d-1:ℕ))
    (br : ℕ→ℕ)
    (hbr : ∀ i < m,∀ z∈G.image (renBranchAddr T (i+1)),
      2^(br i)  ≤  (renBranchDescendants G T i (i+1) z).card ∧
      (renBranchDescendants G T i (i+1) z).card  ≤  2^(br i+1))
    (X : RenBranchGraphState d) (hX : X.Valid basis G T m rank q κ)
    (E e : ℝ) (hE : 0 ≤ E)
    (hprefix : ∀ i,m-X.hi ≤ i → i ≤ m-X.lo →
      renBranchForwardPath br m T (m-X.hi)+q*((i:ℝ)-(m-X.hi:ℕ))-E ≤ renBranchForwardPath br m T i)
    (hcost : let ℓ := X.hi-X.lo
      let N := T*ℓ
      let K := X.Kp*((4:ℝ)^d*(2:ℝ)^ℓ*(2:ℝ)^(E*T+q*T))
      let A := renGraphPairPlateCost d X.B X.C
      (1+(N+1:ℕ)*2^q)*(K*4^q)*(X.Kt*A^q) ≤ renDepthRadius N^(-e)) :
    renDepthRadius (T*(X.hi-X.lo))^(-(q-e)) ≤ X.ratio := by
  let ℓ := X.hi-X.lo
  let N := T*ℓ
  let K := X.Kp*((4:ℝ)^d*(2:ℝ)^ℓ*(2:ℝ)^(E*T+q*T))
  have hKp : 1 ≤ X.Kp := hX.2.2.2.2.1
  have hK : 1 ≤ K := one_le_mul_of_one_le_of_one_le hKp
    (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) (one_le_pow₀ (by norm_num)))
      (Real.one_le_rpow (by norm_num) (by positivity)))
  have hp := forward_point basis G T m rank q κ hT br hbr X hX q E hq hE hprefix
  have hh := weak_ratio_of_point basis G T m rank q κ hq hqd X hX K hK hp
  dsimp only at hh hcost
  have hmul := hh.trans (mul_le_mul_of_nonneg_right hcost X.ratio_nonneg)
  apply (le_of_mul_le_mul_left _ (Real.rpow_pos_of_pos (renDepthRadius_pos N) (-e)))
  calc
    _ = renDepthRadius N^(-q) := by
      change renDepthRadius N^(-e)*renDepthRadius N^(-(q-e))=_
      rw [←Real.rpow_add (renDepthRadius_pos N)]
      congr 1; ring
    _  ≤  _ := hmul

end RenBranchGraphState
end
end Falconer
