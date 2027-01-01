import Falconer.ActualLiteralNamedFullCarrier
import Falconer.ActualShellResidualAlgebra

open Set Metric MeasureTheory
open scoped ContDiff ComplexConjugate
namespace Falconer
noncomputable section
variable {E V : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {d N : ℕ}

/-- The original pair amplitude has unit zeroth jet and pays only
a factor two in angular derivative scale, not an order-dependent
amplitude. Thus the genuine stationary remainder is applied with
its required normalized jet premise. -/
theorem actualLiteralFar_pair_jets
    (ctx : ActualLiteralNamedContext E d N) (a₀ t₀ a i J : ℕ)
    (u : ActualLiteralLiftedEndpoint E V) (Wjet : ℝ) (hW:1≤Wjet)
    (hs : ∀ x,ContDiff ℝ ∞ (fun w:E=>u.symbol ctx a₀ t₀ a i (x,w)))
    (hj : ∀ x w:E,‖w‖=1→∀ k≤J,‖iteratedFDeriv ℝ k (fun q:E=>u.symbol ctx a₀ t₀ a i (x,q)) w‖≤Wjet^k) :
    ∀ x:E×E,
      let amp := fun w:E=>u.symbol ctx a₀ t₀ a i (x.1,w)*conj (u.symbol ctx a₀ t₀ a i (x.2,w))
      ContDiff ℝ ∞ amp ∧
      ∀ w:E,‖w‖=1→∀ k≤J,‖iteratedFDeriv ℝ k amp w‖≤(2*Wjet)^k := by
  intro x
  dsimp only
  refine ⟨(hs x.1).mul ((Complex.conjCLE : ℂ→L[ℝ] ℂ).contDiff.comp (hs x.2)),?_⟩
  intro w hw k hk
  have H := shellStationarySymbol_product_jets
    (fun w:E=>u.symbol ctx a₀ t₀ a i (x.1,w)) (fun w:E=>u.symbol ctx a₀ t₀ a i (x.2,w))
    (hs x.1) (hs x.2) k (A:=1) (B:=1) (W:=Wjet) zero_le_one zero_le_one hW w
    (fun l hl=>by simpa only [one_mul] using hj x.1 w hw l (hl.trans hk))
    (fun l hl=>by simpa only [one_mul] using hj x.2 w hw l (hl.trans hk)) k le_rfl
  simpa only [mul_one,mul_pow] using H

end
end Falconer
