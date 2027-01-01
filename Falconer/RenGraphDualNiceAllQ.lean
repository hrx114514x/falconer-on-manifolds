import Falconer.RenGraphDualNiceGeneralUnconditional
import Falconer.RenGraphDualNiceZeroQ

namespace Falconer
noncomputable section
open Classical Finset Set
variable {d : ℕ}
local notation "Euc" => EuclideanSpace ℝ (Fin d)

/-- Actual unconditional dual Ren nice lower bound, including q=0.
Positive q uses the full original general structured graph theorem;
the zero-q case follows directly from rank-plate pair incidence. -/
theorem renGraph_dual_nice_unconditional
    (basis : OrthonormalBasis (Fin d) ℝ Euc) (k : ℕ) (hk : k+2 ≤ d)
    (q t κ B C : ℝ) (hq : 0 ≤ q) (hqk : q < (k:ℝ)+1)
    (ht : max q (k:ℝ) < t) (htd : t ≤ d) (hκ : 0 < κ) (hB : 0 ≤ B) (hC : 0 ≤ C) :
    ∃ ε : ℝ,0 < ε ∧ ∃ N₀ : ℕ,∀ N≥N₀,renGraphDualNiceLowerAt basis N (k+1) q t κ ε B C := by
  by_cases hq' : q=0
  · subst q
    exact renGraph_dual_nice_zero_q basis (k+1) (by omega) (by omega) t κ B C
      ((le_max_left 0 (k:ℝ)).trans_lt ht) hκ hB hC
  · exact renGraph_dual_nice_general_unconditional basis k hk q t κ B C
      (lt_of_le_of_ne hq (fun h=>hq' h.symm)) hqk ht htd hκ hB hC

end
end Falconer
