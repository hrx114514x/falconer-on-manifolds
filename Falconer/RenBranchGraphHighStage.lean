import Falconer.RenBranchGraphStageProfile
import Falconer.RenGraphRegularRelativeUniform
import Falconer.RenGraphNiceWiden

namespace Falconer
noncomputable section
open Classical Finset Set
variable {d : ℕ}
local notation "Euc" => EuclideanSpace ℝ (Fin d)
namespace RenBranchGraphState

/-- The true local graph factor inherits strict regular improvement
from the same original forward branching secants, at a uniform
choice of exponent and fixed width envelope. -/
theorem regular_gain_of_forward
    (basis : OrthonormalBasis (Fin d) ℝ Euc)
    (G : Finset (Fin d→ℤ)) (T m k : ℕ) (hT : 0 < T) (q κ : ℝ)
    (br : ℕ→ℕ)
    (hbr : ∀ i < m,∀ z∈G.image (renBranchAddr T (i+1)),
      2^(br i)  ≤  (renBranchDescendants G T i (i+1) z).card ∧
      (renBranchDescendants G T i (i+1) z).card  ≤  2^(br i+1))
    (X : RenBranchGraphState d) (hX : X.Valid basis G T m (k+1) q κ)
    (s E : ℝ) (hs : 0 ≤ s) (hE : 0 ≤ E)
    (hprefix : ∀ i,m-X.hi ≤ i → i ≤ m-X.lo →
      renBranchForwardPath br m T (m-X.hi)+s*((i:ℝ)-(m-X.hi:ℕ))-E ≤ renBranchForwardPath br m T i)
    (hupper : ∀ i,m-X.hi ≤ i → i ≤ m-X.lo →
      renBranchForwardPath br m T i ≤ renBranchForwardPath br m T (m-X.hi)+s*((i:ℝ)-(m-X.hi:ℕ))+E)
    (n N₀ : ℕ) (hn : T*(X.hi-X.lo)=2*n) (hN : N₀ ≤ n)
    (B C e : ℝ) (hB : X.B ≤ B) (hC : X.C ≤ C)
    (H : renGraphRegularRelative basis k B C q s κ e N₀)
    (hKp : X.Kp*((4:ℝ)^d*(2:ℝ)^(X.hi-X.lo)*(2:ℝ)^(E*T+s*T)) ≤ renDepthRadius n^(-e))
    (hKr : (2:ℝ)^(T*d+(X.hi-X.lo))*(2:ℝ)^(E*T) ≤ renDepthRadius n^(-e))
    (hKt : X.Kt ≤ renDepthRadius n^(-e)) :
    renDepthRadius n^(-2*q-e) < X.ratio := by
  have hp := forward_point basis G T m (k+1) q κ hT br hbr X hX s E hs hE hprefix
  have hr := forward_midpoint basis G T m (k+1) q κ hT br hbr X hX s E hs hE hupper n hn
  rw [hn] at hp
  obtain ⟨_,_,_,_,hKp0,hKt0,hG,_,_,hPq,hPκ⟩ := hX
  rw [hn] at hG hPq hPκ
  have hg := renGraphNiceGeometry_widen basis _ X.B X.C B C (renDepthRadius_pos _).le hB hC 0 X.P X.S X.F X.D hG
  have hq' := renGraphPlateProfile_widen basis _ X.C C (renDepthRadius_pos _).le hC X.P X.F X.D 1 X.Kt q hPq
  have hκ' := renGraphPlateProfile_widen basis _ X.C C (renDepthRadius_pos _).le hC X.P X.F X.D (k+1) X.Kt κ hPκ
  let Kp := X.Kp*((4:ℝ)^d*(2:ℝ)^(X.hi-X.lo)*(2:ℝ)^(E*T+s*T))
  let Kr := (2:ℝ)^(T*d+(X.hi-X.lo))*(2:ℝ)^(E*T)
  have hKp1 : 1 ≤ Kp := one_le_mul_of_one_le_of_one_le hKp0
    (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) (one_le_pow₀ (by norm_num)))
      (Real.one_le_rpow (by norm_num) (by positivity)))
  have hKr1 : 1 ≤ Kr := one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) (Real.one_le_rpow (by norm_num) (by positivity))
  have hgain := H n hN 0 X.P X.S X.F X.D Kp Kr X.Kt X.Kt hKp1 hKr1 hKt0 hKt0 hKp hKr hKt hKt hg hp hr hq' hκ'
  have hD : 0 < (X.D:ℝ) := by exact_mod_cast hG.2.1
  unfold ratio
  exact (lt_div_iff₀ hD).mpr (by simpa [mul_comm] using hgain)

end RenBranchGraphState
end
end Falconer
