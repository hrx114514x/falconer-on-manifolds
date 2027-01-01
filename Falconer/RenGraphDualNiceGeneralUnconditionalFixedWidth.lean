import Falconer.RenGraphDualNiceGeneralFixedWidth
import Falconer.RenGraphRegularRelativeCompactFixedWidth

namespace Falconer
noncomputable section
open Classical Finset Set
variable {d : ℕ}
local notation "Euc" => EuclideanSpace ℝ (Fin d)

/-- Actual arbitrary-depth dual Ren nice lower bound in the main
admissible positive-q range. The uniform geometry-width regular
gain, itself proved from the unconditional real scalar interval
growth, is selected before the structured chain size, so there is
no circular parameter choice and no deep incidence premise. -/
theorem renGraph_dual_nice_general_fixed_width_unconditional
    (basis : OrthonormalBasis (Fin d) ℝ Euc) (k : ℕ) (hk : k+2 ≤ d)
    (q t κ : ℝ) (hq : 0 < q) (hqk : q < (k:ℝ)+1)
    (ht : max q (k:ℝ) < t) (htd : t ≤ d) (hκ : 0 < κ) :
    ∃ ε : ℝ,0 < ε ∧ ∀ B C : ℝ,0 ≤ B → 0 ≤ C → ∃ N₀ : ℕ,∀ N≥N₀,renGraphDualNiceLowerAt basis N (k+1) q t κ ε B C := by
  let q₀ := max q (k:ℝ)
  let L := min (q₀+(t-q₀)/4) ((d:ℝ)-1)
  have hkd : (k:ℝ)+1 ≤ (d:ℝ)-1 := by
    have hh : ((k+2:ℕ):ℝ) ≤ d := by exact_mod_cast hk
    push_cast at hh
    linarith
  have hqD : q < (d:ℝ)-1 := hqk.trans_le hkd
  have hkD : (k:ℝ) < (d:ℝ)-1 := by linarith
  have hq₀D : q₀ < (d:ℝ)-1 := max_lt_iff.mpr ⟨hqD,hkD⟩
  have hq₀L : q₀ < L := lt_min (by linarith [show q₀ < t from ht]) hq₀D
  have hqL : q < L := (le_max_left _ _).trans_lt hq₀L
  have hkL : (k:ℝ) < L := (le_max_right _ _).trans_lt hq₀L
  have hLD : L ≤ (d:ℝ)-1 := min_le_right _ _
  let β := min 1 (min κ ((L-(k:ℝ))/2))
  have hβ : 0 < β := lt_min (by norm_num) (lt_min hκ (by linarith))
  have hβκ : β ≤ κ := (min_le_right _ _).trans (min_le_left _ _)
  have hβL : β ≤ L-(k:ℝ) := ((min_le_right _ _).trans (min_le_right _ _)).trans (by linarith)
  have hβ1 : renRegularFixedKappa k β ≤ 1 := by
    have hh : β ≤ 1 := min_le_left _ _
    unfold renRegularFixedKappa
    apply (div_le_one (by positivity : 0 < ((k+2:ℕ):ℝ))).mpr
    push_cast
    linarith [Nat.cast_nonneg (α:=ℝ) k]
  have hU : (d:ℝ)-1 ≤ (d-1:ℕ) := by rw [Nat.cast_sub (by omega : 1 ≤ d),Nat.cast_one]
  apply renGraph_dual_nice_general_fixed_width_from_uniform basis k hk q t κ hq hqk ht htd hκ
  exact renGraph_regular_relative_fixed_width_uniform basis k hk q κ β L ((d:ℝ)-1)
    hq hqk hqL hLD hU hβ hβL hβκ hβ1

end
end Falconer
