import Falconer.RenGraphRankMEasyGain
import Falconer.RenBranchLocalCosts

namespace Falconer
noncomputable section
open Classical Finset Set
variable {d : ℕ}
local notation "Euc" => EuclideanSpace ℝ (Fin d)

/-- The zero-q case of the general actual nice lower bound is
elementary rank-plate pair incidence; the positive-q multiscale
gain is not needed. -/
theorem renGraph_dual_nice_zero_q
    (basis : OrthonormalBasis (Fin d) ℝ Euc) (m : ℕ) (hm : 1 ≤ m) (hmd : m ≤ d)
    (t κ B C : ℝ) (ht : 0 < t) (hκ : 0 < κ) (hB : 0 ≤ B) (hC : 0 ≤ C) :
    ∃ ε : ℝ,0 < ε ∧ ∃ N₀ : ℕ,∀ N≥N₀,renGraphDualNiceLowerAt basis N m 0 t κ ε B C := by
  obtain ⟨ε,hε,N₀,H⟩ := renGraph_rankM_easy_gain basis m B C 0 t κ hB hC le_rfl ht hκ hm hmd
  refine ⟨ε,hε,N₀,?_⟩
  intro N hN
  dsimp only [renGraphDualNiceLowerAt]
  intro o P S F D hP hD hbound hcanon hhit hPoint hPq hPκ
  let δ := renDepthRadius N
  let K := ((2:ℝ)^N)^ε
  have hK : K=δ^(-ε) := by
    unfold K δ
    rw [renDepthRadius_neg_rpow,←Real.rpow_natCast,←Real.rpow_mul (by norm_num : 0 ≤ (2:ℝ))]
    congr 1
    ring
  have hpoint : renGraphPointProfile basis δ o P (δ^(-ε)) t := by
    rw [←hK]
    exact hPoint
  have hplate : renGraphPlateProfile basis δ C P F D m (δ^(-ε)) κ := by
    rw [←hK]
    exact hPκ
  have hG : renGraphNiceGeometry basis δ B C o P S F D := ⟨hP,hD,hbound,hcanon,hhit⟩
  have hh := H N hN o P S F D hG hpoint hplate
  have hD1 : 1 ≤ (D:ℝ) := by exact_mod_cast (show 1 ≤ D by omega)
  calc
    _ = K := by unfold K; congr 1; ring
    _  ≤  (D:ℝ)*δ^(-0-ε) := by
      rw [hK,neg_zero,zero_sub]
      simpa using mul_le_mul_of_nonneg_right hD1 (Real.rpow_nonneg (renDepthRadius_pos N).le _)
    _  ≤  _ := hh

end
end Falconer
