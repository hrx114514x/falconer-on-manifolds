import Falconer.RenScalarIntervalFromLi
import Falconer.RenGraphIntermediateFromRealGrowth
import Falconer.RenBGFromWeighted

namespace Falconer
noncomputable section

/-- The earlier real BG scalar hook follows from independent real Li
growth, not from He, BG or the interval hook itself. -/
theorem renRealBGSmallSegment_of_realLi {κ : ℝ} (hκ : 0 < κ)
    (hLi : ∀ κ σ : ℝ, 0 < κ  →  0 < σ  →  σ < 1  →  renRealLiSumProduct κ σ) :
    renRealBGSmallSegment κ :=
  renRealBGSmallSegment_of_weighted hκ
    (renRealIntervalGrowth_of_realLi (by have H : 0 < min κ (1/2) := lt_min hκ (by norm_num); positivity)
      zero_lt_one hLi)

variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)

/-- Actual Ren Theorem 3.7 intermediate slicing under the sole
independent scalar discretized sum-product input. All original
coefficient selection, geometric incidence, and interval-cover
implications are inherited from the checked actual theorem. -/
theorem renGraph_intermediate_from_realLi
    (b : OrthonormalBasis (Fin d) ℝ E) (k : ℕ) (hd : 0 < d) (hk : k+2 ≤ d)
    (q τ κ B Bt : ℝ) (hq : 0 < q) (hqk : q < (k:ℝ)+1)
    (hτ : 0 < τ) (hκ : 0 < κ) (hκ1 : κ ≤ 1) (hB : 1 ≤ B) (hBt : 0 ≤ Bt)
    (hLi : ∀ κ σ : ℝ, 0 < κ  →  0 < σ  →  σ < 1  →  renRealLiSumProduct κ σ) :
    ∃ ε : ℝ,0 < ε ∧ ε ≤ q ∧ ∃ N : ℕ,∀ n≥N,
      let δ := renDepthRadius n
      renGraphIntermediateAffineSliceAt b δ k τ κ B Bt δ (δ^(-ε)) (δ^(-ε))
        (δ^(-2*q+ε)) (δ^ε) ⌊δ^(-q-ε)⌋₊ (δ^ε) :=
  renGraph_intermediate_from_real_growth b k hd hk q τ κ B Bt hq hqk hτ hκ hκ1 hB hBt
    (renRealIntervalGrowth_of_realLi (by positivity) (by norm_num) hLi)

end
end Falconer
