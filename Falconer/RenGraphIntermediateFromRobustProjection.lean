import Falconer.RenScalarIntervalFromRobust
import Falconer.RenGraphIntermediateFromRealGrowth
import Falconer.RenBGFromWeighted

namespace Falconer
noncomputable section

/-- The earlier real BG scalar hook follows from independent rank-one
projection, without assuming BG or interval growth. -/
theorem renRealBGSmallSegment_of_robustProjection {κ : ℝ} (hκ : 0 < κ)
    (hHe : ∀ κ a : ℝ, 0 < κ → κ ≤ 1 → 0 < a → a < 2 → renHePlanarRobust.{0} a κ) :
    renRealBGSmallSegment κ :=
  renRealBGSmallSegment_of_weighted hκ
    (renRealIntervalGrowth_of_robustProjection (by have H : 0 < min κ (1/2) := lt_min hκ (by norm_num); positivity)
      zero_lt_one hHe)

variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)

/-- Actual Ren Theorem 3.7 intermediate slicing under the sole
independent rank-one robust projection input. All original
coefficient selection, geometric incidence, and interval-cover
implications are inherited from the checked actual theorem. -/
theorem renGraph_intermediate_from_robustProjection
    (b : OrthonormalBasis (Fin d) ℝ E) (k : ℕ) (hd : 0 < d) (hk : k+2 ≤ d)
    (q τ κ B Bt : ℝ) (hq : 0 < q) (hqk : q < (k:ℝ)+1)
    (hτ : 0 < τ) (hκ : 0 < κ) (hκ1 : κ ≤ 1) (hB : 1 ≤ B) (hBt : 0 ≤ Bt)
    (hHe : ∀ κ a : ℝ, 0 < κ → κ ≤ 1 → 0 < a → a < 2 → renHePlanarRobust.{0} a κ) :
    ∃ ε : ℝ,0 < ε ∧ ε ≤ q ∧ ∃ N : ℕ,∀ n≥N,
      let δ := renDepthRadius n
      renGraphIntermediateAffineSliceAt b δ k τ κ B Bt δ (δ^(-ε)) (δ^(-ε))
        (δ^(-2*q+ε)) (δ^ε) ⌊δ^(-q-ε)⌋₊ (δ^ε) :=
  renGraph_intermediate_from_real_growth b k hd hk q τ κ B Bt hq hqk hτ hκ hκ1 hB hBt
    (renRealIntervalGrowth_of_robustProjection (by positivity) (by norm_num) hHe)

end
end Falconer
