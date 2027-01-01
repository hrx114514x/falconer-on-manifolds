import Falconer.RenCapRankPlane
import Falconer.RadialMiddleNumeric

namespace Falconer
noncomputable section
open Set Metric MeasureTheory Filter
open scoped ENNReal
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]

/-- One uniform dyadic-depth threshold absorbs the fixed subspace
annular cover loss, proving the exact normalized middle-fibre
plate profile with any prescribed positive extra loss. -/
theorem ren_radial_noninteger_cap_plane
    (k : ℕ) {q η η' : ℝ} (hq : (k:ℝ)<q) (hη : 0≤η) (hgap : η<η') :
    ∃ N₀ : ℕ, ∀ j l : ℕ, N₀≤l-j →
      let δ := radialMiddleDelta j l
      ∀ (ν : Measure E) [IsProbabilityMeasure ν],
      ν (sphere (0:E) 1)ᶜ=0 →
      (∀ v r, δ≤r → r≤1 → ν (closedBall v r)≤ENNReal.ofReal (δ^(-η)*r^q)) →
      (∀ v r, δ≤r → r≤1 → ν (closedBall v r)≤ENNReal.ofReal (δ^(-η')*r^q)) ∧
      (∀ W : Submodule ℝ E, Module.finrank ℝ W=k+1 → ∀ r, δ≤r → r≤1 →
        ν {x | ‖Wᗮ.orthogonalProjection x‖≤r}≤ENNReal.ofReal (δ^(-η')*r^(q-(k:ℝ)))) := by
  have hq0 : 0≤q := (Nat.cast_nonneg k).trans hq.le
  let C : ℝ := 2*(k+1:ℕ)*3^k*3^q
  have hC : 0≤C := by dsimp [C]; positivity
  have hev := (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ)<2)).eventually
    ((tendsto_rpow_atTop (sub_pos.mpr hgap)).eventually_ge_atTop C)
  obtain ⟨N₀,hN₀⟩ := Filter.eventually_atTop.mp hev
  refine ⟨N₀,?_⟩
  intro j l hN δ ν inst hsphere hcap
  let R : ℝ := (2:ℝ)^(l-j)
  have hR : 0<R := by positivity
  have hδ : 0<δ := by unfold δ radialMiddleDelta; positivity
  have hδ1 : δ≤1 := by
    unfold δ radialMiddleDelta
    rw [←Real.rpow_zero (2:ℝ)]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (neg_nonpos.mpr (Nat.cast_nonneg _))
  have he : δ=R⁻¹ := by
    unfold δ radialMiddleDelta R
    rw [Real.rpow_neg (by norm_num : (0:ℝ)≤2),Real.rpow_natCast]
  have hpay : C*δ^(-η)≤δ^(-η') := by
    rw [he,Real.inv_rpow hR.le,Real.inv_rpow hR.le,←Real.rpow_neg hR.le,←Real.rpow_neg hR.le,neg_neg,neg_neg]
    calc
      _ ≤ R^(η'-η)*R^η := mul_le_mul_of_nonneg_right (hN₀ (l-j) hN) (Real.rpow_nonneg hR.le _)
      _ = _ := by rw [←Real.rpow_add hR]; congr 1; ring
  have hK : 1≤δ^(-η) := by
    rw [he,Real.inv_rpow hR.le,←Real.rpow_neg hR.le,neg_neg]
    exact Real.one_le_rpow (one_le_pow₀ (by norm_num)) hη
  constructor
  · intro v r hr hr1
    exact (hcap v r hr hr1).trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_ge hδ hδ1 (by linarith))
        (Real.rpow_nonneg (hδ.le.trans hr) _)))
  · intro W hW r hr hr1
    have hh := ren_cap_implies_rank_plane ν (by simp) hsphere hδ hq0 hK hcap k W hW r hr hr1
    exact hh.trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right hpay (Real.rpow_nonneg (hδ.le.trans hr) _)))

end
end Falconer
