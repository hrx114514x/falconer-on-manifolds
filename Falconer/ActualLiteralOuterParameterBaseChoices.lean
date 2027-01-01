import Falconer.ActualLiteralOuterParameterChoices
namespace Falconer
noncomputable section
/-- Outer trimming must also lie below the uniform positive class cut.
Shrink only the class-scale loss, preserving all original margins. -/
theorem actualLiteral_outer_parameter_base_choices (d:ℕ) (hd:0<d) (s:ℝ) (hs:(d:ℝ)/2<s) :
    ∃ β>0,∀ σ₀:ℝ,0<σ₀→σ₀≤1→
      ∃ err>0,∃ lam>0,∃ κclass>0,
        err≤σ₀∧lam≤σ₀∧lam≤1∧err+lam+κclass≤σ₀ ∧
        β+(err+lam+κclass)<(s-(d:ℝ)/2)/4 ∧ lam≤β/(2*(d:ℝ)) ∧
        ∃ σcap>0,σcap<σ₀ ∧ ∃ rectBudget>0,2*rectBudget<β/2 := by
  obtain ⟨β,hβ,H⟩ := actualLiteral_outer_parameter_choices d s hs
  refine ⟨β,hβ,?_⟩
  intro σ₀ hσ hσ₁
  obtain ⟨err,herr,lam,hlam,κ,hκ,herrσ,hlamσ,hlam1,hsum,hsmall,σcap,hσcap,hσcap₀,ξ,hξ,hξβ⟩ :=
    H σ₀ hσ hσ₁
  let lam' := min lam (β/(2*(d:ℝ)))
  have hld : lam'≤lam := min_le_left _ _
  have hl' : 0<lam' := lt_min hlam (div_pos hβ (by positivity))
  exact ⟨err,herr,lam',hl',κ,hκ,herrσ,hld.trans hlamσ,hld.trans hlam1,by linarith,by linarith,
    min_le_right _ _,σcap,hσcap,hσcap₀,ξ,hξ,hξβ⟩
end
end Falconer
