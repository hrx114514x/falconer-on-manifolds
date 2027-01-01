import Falconer.CapMixedDifference
import Falconer.GraphAffineJets
import Falconer.SignedGraphRejection

/-! For the actual difference of two spatially close phases, the signed
slope jets required by rectangular rejection follow from same-parent mixed
angular jets. This does not require upper-bounding the slope at order zero. -/
open scoped ContDiff
namespace Falconer

variable {X E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem graphSlice_sameParent_budget (G : X → E → ℝ) (j : ℕ) (hj : 0 < j)
    {U : Set X} (hU : Convex ℝ U) {x y : X} (hx : x ∈ U) (hy : y ∈ U)
    (hfx : ContDiff ℝ ∞ (G x)) (hfy : ContDiff ℝ ∞ (G y))
    (z : E) (L : ℝ →L[ℝ] E) (hL : ‖L‖ ≤ 1) (t : ℝ)
    {C τ W sign : ℝ} (hC : 0 ≤ C) (hτ : 0 < τ) (hW : 1 ≤ W)
    (hd : ‖x-y‖ / τ ≤ W) (hsign : sign = 1 ∨ sign = -1)
    (hm : ∀ w ∈ U,
      DifferentiableAt ℝ (fun v => iteratedFDeriv ℝ (j+1) (G v) (z + L t)) w)
    (hb : ∀ w ∈ U,
      ‖fderiv ℝ (fun v => iteratedFDeriv ℝ (j+1) (G v) (z + L t)) w‖ ≤ C) :
    ‖iteratedFDeriv ℝ j
      (fun u => sign * deriv (fun r => G x (z + L r) - G y (z + L r)) u) t‖ ≤
      τ * (C * W^j) := by
  let P : ℝ → ℝ := fun r => G x (z + L r) - G y (z + L r)
  have hP : ContDiff ℝ ∞ P :=
    (hfx.sub hfy).comp (contDiff_const.add L.contDiff)
  have hD : ContDiff ℝ ∞ (deriv P) := by
    simpa only [fderiv_deriv] using
      (contDiff_infty_iff_fderiv.mp hP).2.clm_apply (contDiff_const (c := (1 : ℝ)))
  have hs : ‖sign‖ = 1 := by rcases hsign with rfl | rfl <;> norm_num
  change ‖iteratedFDeriv ℝ j (sign • deriv P) t‖ ≤ _
  rw [iteratedFDeriv_const_smul_apply (hD.contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top))]
  have hnorm := norm_smul_le sign (iteratedFDeriv ℝ j (deriv P) t)
  rw [hs, one_mul] at hnorm
  apply hnorm.trans
  apply graph_positive_jet_budget _ hC hτ hW hd hj
  have hh := graphAffine_difference_slopeJet_le (G x) (G y) j
    (hfx.of_le (WithTop.coe_le_coe.mpr le_top))
    (hfy.of_le (WithTop.coe_le_coe.mpr le_top)) z L t
  have hh' := capMixed_jet_difference_le G (j+1) hU (z + L t) hm hb hx hy
  exact hh.trans ((mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hL)).trans hh')

end Falconer
