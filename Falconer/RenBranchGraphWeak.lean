import Falconer.RenBranchGraphStageProfile
import Falconer.RenGraphDualWeakRatio

namespace Falconer
noncomputable section
open Classical Finset Set
variable {d : ℕ}
namespace RenBranchGraphState

local notation "Euc" => EuclideanSpace ℝ (Fin d)

theorem weak_ratio_of_point
    (basis : OrthonormalBasis (Fin d) ℝ Euc)
    (G : Finset (Fin d→ℤ)) (T m rank : ℕ) (q κ : ℝ)
    (hq : 0 ≤ q) (hqd : q < (d-1:ℕ))
    (X : RenBranchGraphState d) (hX : X.Valid basis G T m rank q κ)
    (K : ℝ) (hK : 1 ≤ K)
    (hpoint : renGraphPointProfile basis (renDepthRadius (T*(X.hi-X.lo))) 0 X.P K q) :
    let N := T*(X.hi-X.lo)
    let A := renGraphPairPlateCost d X.B X.C
    renDepthRadius N^(-q) ≤ (1+(N+1:ℕ)*2^q)*(K*4^q)*(X.Kt*A^q)*X.ratio := by
  dsimp only
  obtain ⟨_,_,hB,hC,_,hKt,hGeom,_,_,hPlate,_⟩ := hX
  let N := T*(X.hi-X.lo)
  let A := renGraphPairPlateCost d X.B X.C
  have hθ : ((d-1:ℕ)-q)/((d-1:ℕ)-q)=1 := div_self (sub_pos.mpr hqd).ne'
  have h := renGraph_dual_weak_ratio basis N X.B X.C K X.Kt q q hB hC hK hKt
    hq le_rfl hqd.le hqd 0 X.P X.S X.F X.D hGeom hpoint hPlate
  dsimp only at h
  rw [hθ,sub_self,Real.rpow_zero,Real.rpow_zero,Real.rpow_one,mul_one,mul_one] at h
  have hD : 0<(X.D:ℝ) := by exact_mod_cast hGeom.2.1
  apply (le_of_mul_le_mul_left _ hD)
  calc
    _ ≤ (1+(N+1:ℕ)*2^q)*(K*4^q)*(X.Kt*A^q)*X.S.card := h
    _ = _ := by
      change (1+(N+1:ℕ)*2^q)*(K*4^q)*(X.Kt*A^q)*X.S.card = X.D*((1+(N+1:ℕ)*2^q)*(K*4^q)*(X.Kt*A^q)*X.ratio)
      unfold ratio
      field_simp [hD.ne'] <;> ring

end RenBranchGraphState
end
end Falconer
