import Falconer.ActualLiteralNamedFullHighSelect
open Set MeasureTheory Metric
open scoped ENNReal
namespace Falconer
noncomputable section
variable {E V : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {d N : ℕ}

/-- An exact real B high-frame estimate provides the literal high output,
provided the actual parent energy is finite and selected descendants
retain their genuine endpoint sphere bounds. -/
theorem actualLiteralHighBOutput_of_real
    (ctx : ActualLiteralNamedContext E d N)
    (a t p v i : ℕ) (P Q P' Q' : List (Fin d→Bool))
    (u w : ActualLiteralLiftedEndpoint E V)
    (iu : Fin (endpointWordSplits u.word).length)
    (iw : Fin (endpointWordSplits w.word).length)
    (KB EB : ℝ)
    (hvalid : (ActualLiteralFullState.lifted a t p v i P' Q' (u.childWord iu) (w.childWord iw)).valid)
    (hP : P'.take a=P) (hQ : Q'.take a=Q)
    (hb₁ : ∀ x (q:DirectionSphere E),‖(u.childWord iu).symbol ctx a t p i (x,q)‖≤1)
    (hb₂ : ∀ x (q:DirectionSphere E),‖(w.childWord iw).symbol ctx a t p i (x,q)‖≤1)
    (hFin : actualLiteralHighParentH ctx a t v i P Q u w≠∞)
    (hPay : ctx.fullEnergy (.lifted a t a v i P Q u w) ≤
      KB*ctx.fullEnergy (.lifted a t p v i P' Q' (u.childWord iu) (w.childWord iw))+EB) :
    Nonempty (ActualLiteralHighBOutput ctx a t p v i P Q u w KB EB) := by
  refine ⟨⟨P',Q',iu,iw,hvalid.1,hvalid.2.1,hP,hQ,hb₁,hb₂,?_⟩⟩
  rw [←ENNReal.ofReal_toReal hFin]
  exact ENNReal.ofReal_le_ofReal hPay
end
end Falconer
