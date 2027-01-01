import Falconer.RenBranchGraphChain

namespace Falconer
noncomputable section
open Classical Finset Set
namespace RenBranchGraphState

/-- A fixed power of the initial logarithmic envelope pays every
actual inherited rank plate profile along the finite original chain. -/
theorem plateEnvelope_explicit (d : ℕ) (Bmax Cmax J q κ : ℝ)
    (hB : 0 ≤ Bmax) (hC : 0 ≤ Cmax) (hJ : 1 ≤ J) (hq : 0 ≤ q) (hκ : 0 ≤ κ) :
    let A₀ : ℝ := 1+2*(d:ℝ)*(Cmax+1)+4*d+4*((d:ℝ)*(3*Bmax+Cmax))*d
    let A₁ : ℝ := 1+(d:ℝ)*(5+Cmax)+(2*(d:ℝ)*(Bmax+1)+(d:ℝ)*(3*Bmax+Cmax)+1)*(1+2*d)+d+2*d*(Cmax+1)
    let H₀ := 64*max (max (A₀^q) (A₀^κ)) (max (A₁^q) (A₁^κ))
    1 ≤ H₀ ∧ 1 ≤ H₀*J^4 ∧ plateEnvelope d Bmax Cmax J q κ (H₀*J^4) := by
  dsimp only
  let A₀ : ℝ := 1+2*(d:ℝ)*(Cmax+1)+4*d+4*((d:ℝ)*(3*Bmax+Cmax))*d
  let A₁ : ℝ := 1+(d:ℝ)*(5+Cmax)+(2*(d:ℝ)*(Bmax+1)+(d:ℝ)*(3*Bmax+Cmax)+1)*(1+2*d)+d+2*d*(Cmax+1)
  let H₀ := 64*max (max (A₀^q) (A₀^κ)) (max (A₁^q) (A₁^κ))
  have hA₀ : 1 ≤ A₀ := by unfold A₀; nlinarith [show 0 ≤ 2*(d:ℝ)*(Cmax+1)+4*d+4*((d:ℝ)*(3*Bmax+Cmax))*d by positivity]
  have hA₁ : 1 ≤ A₁ := by unfold A₁; nlinarith [show 0 ≤ (d:ℝ)*(5+Cmax)+(2*(d:ℝ)*(Bmax+1)+(d:ℝ)*(3*Bmax+Cmax)+1)*(1+2*d)+d+2*d*(Cmax+1) by positivity]
  have hH : 1 ≤ H₀ := one_le_mul_of_one_le_of_one_le (by norm_num)
    (((Real.one_le_rpow hA₀ hq).trans (le_max_left _ _)).trans (le_max_left _ _))
  refine ⟨hH,one_le_mul_of_one_le_of_one_le hH (one_le_pow₀ hJ),?_⟩
  intro B C hB0 hB1 hC0 hC1
  dsimp only
  let a₀ : ℝ := 1+2*(d:ℝ)*(C+1)+4*d+4*((d:ℝ)*(3*B+C))*d
  let a₁ : ℝ := 1+(d:ℝ)*(5+C)+(2*(d:ℝ)*(B+1)+(d:ℝ)*(3*B+C)+1)*(1+2*d)+d+2*d*(C+1)
  have h0 : a₀ ≤ A₀ := by unfold a₀ A₀; gcongr
  have h1 : a₁ ≤ A₁ := by unfold a₁ A₁; gcongr
  have h0' : max (a₀^q) (a₀^κ) ≤ max (max (A₀^q) (A₀^κ)) (max (A₁^q) (A₁^κ)) :=
    (max_le_max (Real.rpow_le_rpow (by unfold a₀; positivity) h0 hq)
      (Real.rpow_le_rpow (by unfold a₀; positivity) h0 hκ)).trans (le_max_left _ _)
  have h1' : max (a₁^q) (a₁^κ) ≤ max (max (A₀^q) (A₀^κ)) (max (A₁^q) (A₁^κ)) :=
    (max_le_max (Real.rpow_le_rpow (by unfold a₁; positivity) h1 hq)
      (Real.rpow_le_rpow (by unfold a₁; positivity) h1 hκ)).trans (le_max_right _ _)
  constructor
  · change 8*J^2*max (a₀^q) (a₀^κ) ≤ H₀*J^4
    calc
      _  ≤  64*J^4*max (max (A₀^q) (A₀^κ)) (max (A₁^q) (A₁^κ)) := by
        have hp : J^2 ≤ J^4 := pow_le_pow_right₀ hJ (by norm_num)
        have hf : 8*J^2 ≤ 64*J^4 := by nlinarith [show 0 ≤ J^4 by positivity]
        exact mul_le_mul hf h0' ((Real.rpow_nonneg (by unfold a₀; positivity) _).trans (le_max_left _ _)) (by positivity)
      _ = _ := by unfold H₀; ring
  · change 64*J^4*max (a₁^q) (a₁^κ) ≤ H₀*J^4
    calc
      _  ≤  64*J^4*max (max (A₀^q) (A₀^κ)) (max (A₁^q) (A₁^κ)) := mul_le_mul_of_nonneg_left h1' (by positivity)
      _ = _ := by unfold H₀; ring

end RenBranchGraphState
end
end Falconer
