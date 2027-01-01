import Falconer.RenGraphIntermediateFromHe
import Falconer.RenStrongSlicePowerFromIntermediate
import Falconer.RenUniformSubpower

namespace Falconer
noncomputable section
open Filter
open scoped Topology
variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)

/-- Actual standalone strong slicing theorem derived from the
independent real He fat-interval theorem, after finite original
exhaustion. Useful independently of the regular graph reduction. -/
theorem renGraph_strong_from_He
    (b : OrthonormalBasis (Fin d) ℝ E) (k : ℕ) (hd : 0<d) (hk : k+2≤d)
    (q τ κ B Bt : ℝ) (hq : 0<q) (hqk : q<(k:ℝ)+1)
    (hτ : 0<τ) (hκ : 0<κ) (hκ1 : κ≤1) (hB : 1≤B) (hBt : 0≤Bt)
    (hHe : renRealHeFatInterval (τ/2)) :
    ∃ η : ℝ,0<η ∧ 2*η≤q ∧ ∃ N : ℕ,∀ n≥N,
      let δ := renDepthRadius n
      renGraphStrongAffineSliceAt b δ k τ κ B Bt δ (δ^(-η)) (δ^(-3*η))
        (δ^(-2*q+12*η)) (δ^(12*η)) (δ^(-q-12*η)) (δ^(12*η)) := by
  obtain ⟨ε,hε,hεq,N,hWeak⟩ := renGraph_intermediate_from_He b k hd hk q τ κ B Bt hq hqk
    hτ hκ hκ1 hB hBt hHe
  let η := ε/48
  have hη : 0<η := by positivity
  have hηq : 2*η≤q := by dsimp [η]; linarith
  have hEq : 48*η=ε := by unfold η; ring
  have hEq' : -48*η= -ε := by linarith
  obtain ⟨Ns,hNs⟩ := Filter.eventually_atTop.mp ((renDepthRadius_rpow_tendsto_zero (12*η) (by positivity)).eventually
    (gt_mem_nhds (show (0:ℝ)<1/4 by norm_num)))
  refine ⟨η,hη,hηq,max N Ns,?_⟩
  intro n hn
  dsimp only
  have hWeak' : renGraphIntermediateAffineSliceAt b (renDepthRadius n) k τ κ B Bt (renDepthRadius n)
    ((renDepthRadius n)^(-48*η)) ((renDepthRadius n)^(-48*η)) ((renDepthRadius n)^(-2*q+48*η))
    ((renDepthRadius n)^(48*η)) ⌊(renDepthRadius n)^(-q-48*η)⌋₊ ((renDepthRadius n)^(48*η)) := by
    rw [hEq,hEq']
    exact hWeak n ((le_max_left _ _).trans hn)
  exact renGraphStrongAffineSlice_power_from_intermediate b (renDepthRadius n) k τ κ B Bt (renDepthRadius n) q η
    (renDepthRadius_pos n) (by unfold renDepthRadius; exact pow_le_one₀ (by norm_num) (by norm_num))
    hη (hNs n ((le_max_right _ _).trans hn)) hWeak'

/-- Actual standalone strong slicing theorem derived from the
independent real Bourgain–Gamburd small-segment theorem, after finite original
exhaustion. Useful independently of the regular graph reduction. -/
theorem renGraph_strong_from_BG
    (b : OrthonormalBasis (Fin d) ℝ E) (k : ℕ) (hd : 0<d) (hk : k+2≤d)
    (q τ κ B Bt : ℝ) (hq : 0<q) (hqk : q<(k:ℝ)+1)
    (hτ : 0<τ) (hκ : 0<κ) (hκ1 : κ≤1) (hB : 1≤B) (hBt : 0≤Bt)
    (hBG : renRealBGSmallSegment ((τ/2)/2)) :
    ∃ η : ℝ,0<η ∧ 2*η≤q ∧ ∃ N : ℕ,∀ n≥N,
      let δ := renDepthRadius n
      renGraphStrongAffineSliceAt b δ k τ κ B Bt δ (δ^(-η)) (δ^(-3*η))
        (δ^(-2*q+12*η)) (δ^(12*η)) (δ^(-q-12*η)) (δ^(12*η)) := by
  exact renGraph_strong_from_He b k hd hk q τ κ B Bt hq hqk hτ hκ hκ1 hB hBt
    (renRealHeFatInterval_of_BG (by positivity) hBG)

end
end Falconer
