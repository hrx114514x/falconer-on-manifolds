import Falconer.ActualLiteralGlobalPaymentNumeric
namespace Falconer
noncomputable section

/-- Fix the profile gap before the rounded recursion losses, then
fix the class regularity/omitted mass allowances below the resulting
slack. The genuine profile cut and outer final gain can use one
common fixed eprof, without depending on the original class. -/
theorem actualLiteral_outer_parameter_choices (d:ℕ) (s:ℝ) (hs:(d:ℝ)/2<s) :
    ∃ β>0,∀ σ₀:ℝ,0<σ₀→σ₀≤1→
      ∃ err>0,∃ lam>0,∃ κclass>0,
        err≤σ₀∧lam≤σ₀∧lam≤1∧err+lam+κclass≤σ₀∧
        β+(err+lam+κclass)<(s-(d:ℝ)/2)/4 ∧
        ∃ σcap>0,σcap<σ₀ ∧ ∃ rectBudget>0,2*rectBudget<β/2 := by
  let gap:=s-(d:ℝ)/2
  have hg:0<gap:=sub_pos.mpr hs
  let β:=gap/16
  have hβ:0<β:=by dsimp [β];positivity
  refine ⟨β,hβ,?_⟩
  intro σ₀ hσ hσ1
  let e:=min (σ₀/4) (gap/64)
  have he:0<e:=lt_min (by positivity) (by positivity)
  have hσe:e≤σ₀/4:=min_le_left _ _
  have hge:e≤gap/64:=min_le_right _ _
  refine ⟨e,he,e,he,e,he,by linarith,by linarith,by linarith,by linarith,?_ ,
    σ₀/4,by positivity,by linarith,β/16,by positivity,by linarith⟩
  change β+(e+e+e)<gap/4
  dsimp [β]
  linarith
end
end Falconer
