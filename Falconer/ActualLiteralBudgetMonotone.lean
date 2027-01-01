import Falconer.ActualLiteralNamedFullCoeff
import Falconer.ActualDescriptorSymbolBudget
open Set
namespace Falconer
noncomputable section
variable {E V : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
 [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [CompleteSpace E] [HasContDiffBump E] [Nontrivial E]
 [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {d N : ℕ}

/-- The exact inherited angular normalizer is never replaced on a
later state. The original mask count and longest remaining angular
scale decrease, so the same original Wnorm pays every descendant. -/
theorem actualLiteral_maskBudget_antitone (A : ℕ→ℝ)
    (q N a₀ t₀ a b : ℕ) (hab : a≤b) (R σ c Cmask Wnorm : ℝ)
    (hR:0<R) (hc : 0<c) (hCmask : 0≤Cmask)
    (hWnorm : max 1 ((actualNamedActiveDescriptors A q N a₀ t₀ a).card:ℝ)*Cmask*
      (c⁻¹*directionTestScale R σ (actualDescentActiveLength A q N a₀ t₀ a))≤Wnorm) :
    max 1 ((actualNamedActiveDescriptors A q N a₀ t₀ b).card:ℝ)*Cmask*
      (c⁻¹*directionTestScale R σ (actualDescentActiveLength A q N a₀ t₀ b))≤Wnorm := by
  have hcard : ((actualNamedActiveDescriptors A q N a₀ t₀ b).card:ℝ)≤
      (actualNamedActiveDescriptors A q N a₀ t₀ a).card := by
    exact_mod_cast Finset.card_le_card (actualNamedActiveDescriptors_antitone A q N a₀ t₀ a b hab)
  have hL := actualDescentActiveLength_antitone A (a₀:=a₀) (t₀:=t₀) (q:=q) (N:=N) hab
  have hscale : directionTestScale R σ (actualDescentActiveLength A q N a₀ t₀ b)≤
      directionTestScale R σ (actualDescentActiveLength A q N a₀ t₀ a) := by
    unfold directionTestScale
    exact max_le_max le_rfl (mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by exact_mod_cast hL)) (Real.rpow_nonneg (le_of_lt (show 0<R by exact hR)) _))
  refine le_trans ?_ hWnorm
  exact mul_le_mul (mul_le_mul_of_nonneg_right (max_le_max le_rfl hcard) hCmask)
    (mul_le_mul_of_nonneg_left hscale (inv_nonneg.mpr hc.le))
    (mul_nonneg (inv_nonneg.mpr hc.le) (directionTestScale_pos R σ _).le)
    (mul_nonneg (zero_le_one.trans (le_max_left _ _)) hCmask)

/-- Ordered Leibniz descendants preserve every piece of persistent
geometric and modulation metadata, shortening only the word. -/
theorem ActualLiteralLiftedEndpoint.childWord_metadata (u : ActualLiteralLiftedEndpoint E V)
    (j : Fin (endpointWordSplits u.word).length) :
    (u.childWord j).cap=u.cap ∧ (u.childWord j).axial=u.axial ∧
    (u.childWord j).pole=u.pole ∧ (u.childWord j).tangent=u.tangent ∧
    (u.childWord j).scale=u.scale ∧ (u.childWord j).spatial=u.spatial ∧
    (u.childWord j).modulation=u.modulation ∧ (u.childWord j).word.length≤u.word.length :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,u.childWord_length_le j⟩
end
end Falconer
