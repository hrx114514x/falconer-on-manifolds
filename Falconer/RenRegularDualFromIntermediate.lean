import Falconer.RenGraphRegularDualGain
import Falconer.RenStrongSlicePowerFromIntermediate

namespace Falconer
noncomputable section
open Classical Finset Set Filter
variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)

/-- Regular dual gain with only the smaller intermediate slicing
premise. The full strong slicing theorem is derived by actual finite
exhaustion, so is no longer an independent hypothesis. -/
theorem renGraph_regular_dual_gain_from_intermediate
    (b : OrthonormalBasis (Fin d) ℝ E) (k : ℕ) (hk : k+1≤d)
    (B C q t κ β η : ℝ) (hB : 0≤B) (hC : 0≤C)
    (hq : 0≤q) (hqt : q<t) (ht : t≤(d-1:ℕ))
    (hβ : 0<β) (hβt : β≤t-(k:ℝ)) (hβκ : β≤κ)
    (hη : 0<η) (hηq : 2*η≤q)
    (hIntermediate : ∃ Ns : ℕ,∀ n≥Ns,
      let δ := renDepthRadius n
      let Bmax := renRegularFixedBound d B C
      renGraphIntermediateAffineSliceAt b δ k (t-q) (renRegularFixedKappa k β) Bmax (4*Bmax+C+2) δ
        (δ^(-48*η)) (δ^(-48*η)) (δ^(-2*q+48*η)) (δ^(48*η)) ⌊δ^(-q-48*η)⌋₊ (δ^(48*η))) :
    ∃ σ : ℝ,σ>0 ∧ ∃ N : ℕ,∀ n≥N,
      ∀ (o : Fin d→ℝ) (P : Finset (Fin d→ℤ)) (T : Finset (RenGraphNetTube d))
      (F : (Fin d→ℤ)→Finset (RenGraphNetTube d)) (D : ℕ),
      let δ := renDepthRadius (2*n)
      let Δ := renDepthRadius n
      let K := δ^(-σ)
      renGraphNiceGeometry b δ B C o P T F D →
      renGraphPointProfile b δ o P K t →
      ((P.image (RenGraphNetTube.coarsePoint o δ Δ)).card:ℝ)≤K*Δ^(-t) →
      renGraphPlateProfile b δ C P F D 1 K q →
      renGraphPlateProfile b δ C P F D (k+1) K κ →
      δ^(-2*q-σ)≤(T.card:ℝ) := by
  apply renGraph_regular_dual_gain_from_strong b k hk B C q t κ β η hB hC hq hqt ht hβ hβt hβκ hη hηq
  obtain ⟨Ns,hNs⟩ := hIntermediate
  obtain ⟨Nsmall,hNsmall⟩ := Filter.eventually_atTop.mp
    ((renDepthRadius_rpow_tendsto_zero (12*η) (by positivity)).eventually
      (gt_mem_nhds (show (0:ℝ)<1/4 by norm_num)))
  refine ⟨max Ns Nsmall,?_⟩
  intro n hn
  dsimp only
  exact renGraphStrongAffineSlice_power_from_intermediate b (renDepthRadius n) k (t-q)
    (renRegularFixedKappa k β) (renRegularFixedBound d B C) (4*renRegularFixedBound d B C+C+2)
    (renDepthRadius n) q η (renDepthRadius_pos n)
    (by unfold renDepthRadius; exact pow_le_one₀ (by norm_num) (by norm_num))
    hη (hNsmall n ((le_max_right _ _).trans hn)) (hNs n ((le_max_left _ _).trans hn))

end
end Falconer
