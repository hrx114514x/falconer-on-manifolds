import Falconer.RenScalarCoverBridge
import Falconer.RenSliceRatios

namespace Falconer
noncomputable section
open Finset Set Metric
open scoped BigOperators Pointwise
open Classical
set_option maxHeartbeats 2000000

/-- Two genuinely small mixed real sums with a common finite reference
X,Y transfer to the corresponding ratio-good scalar and the
self-sum of the same X. No new scalar set is generated. -/
theorem renReal_ratio_good {h L U K : ℝ} (hh : 0<h) (hL : 0<L) (hK : 1≤K)
    (X Y : Finset ℝ) (hYn : Y.Nonempty) (a b : ℝ) (hb : b≠0)
    (H : ℕ) (ha : |a/b|≤H) (hHK : (H:ℝ)≤K)
    (hx : L≤renBSGBallNum h (X:Set ℝ))
    (hay : L≤renBSGBallNum h (a • (Y:Set ℝ)))
    (hby : L≤renBSGBallNum h (b • (Y:Set ℝ)))
    (hsa : (renBSGBallNum h ((X:Set ℝ)+a • (Y:Set ℝ)):ℝ)≤U)
    (hsb : (renBSGBallNum h ((X:Set ℝ)+b • (Y:Set ℝ)):ℝ)≤U)
    (hKdouble : renSliceRuzsaCost 1*U^2≤K*L^2)
    (hKratio : renSliceRuzsaCost 1^3*renSliceDilationCost 1 H*U^4≤K*L^4) :
    renScalarRealGood h (X:Set ℝ) K 1 ∧ renScalarRealGood h (X:Set ℝ) K (a/b) := by
  rw [renScalarRealGood_iff,renScalarRealGood_iff]
  apply renSlice_ratio_good hh hL hK _ _ (renRealFinite_bounded X) (renRealFinite_bounded Y)
    _ a hb H ha hHK _ _ _ _ _ hKdouble hKratio
  · exact Set.Nonempty.image _ (by exact_mod_cast hYn)
  · simpa [renScalarRealBallNum] using hx
  · rw [←renScalarRealEquiv_image_smul,renScalarRealBallNum]
    exact hay
  · rw [←renScalarRealEquiv_image_smul,renScalarRealBallNum]
    exact hby
  · rw [←renScalarRealEquiv_image_mixed,renScalarRealBallNum]
    exact hsa
  · rw [←renScalarRealEquiv_image_mixed,renScalarRealBallNum]
    exact hsb

end
end Falconer
