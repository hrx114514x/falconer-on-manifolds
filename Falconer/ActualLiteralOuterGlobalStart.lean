import Falconer.ActualLiteralGlobalAdmissible
import Falconer.ActualLiteralGlobalEnergyBound
open Set MeasureTheory
namespace Falconer
noncomputable section
variable {E V:Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {d N:ℕ}
/-- Exact actual outer lifted initial state: two duplicated endpoint
words share one real cap chart but retain independent angular
variables. The global recursion applies at level zero without an
independent raw initial carrier. -/
theorem ActualLiteralGlobalGood.outer_lifted
    (ctx:ActualLiteralNamedContext E d N) (base:ℕ)
    (sep dmin dmax GM GA c:ℝ) (mOrder Ncap:ℕ)
    (η:Fin Ncap→E→ℝ) (L:Fin Ncap→(ℝ×V)≃L[ℝ] E)
    (pole:Fin Ncap→E) (T:Fin Ncap→V→ₗᵢ[ℝ] E)
    (hbase:base≤N) (P Q:List (Fin d→Bool))
    (hP:0<ctx.measure.real (SuffixParent ctx.basis ctx.origin ctx.cube P))
    (hQ:0<ctx.measure.real (SuffixParent ctx.basis ctx.origin ctx.cube Q))
    (u w:ActualLiteralLiftedEndpoint E V)
    (hPair:ActualLiteralPairAdmissible ctx base N base GM GA c mOrder η L pole T u w) :
    ActualLiteralGlobalGood ctx base sep dmin dmax GM GA c mOrder Ncap η L pole T
      (.lifted base N base N 0 P Q u w) :=
  ⟨ActualDescentFrame.historyGood_outer hbase,le_rfl,hP,hQ,hPair⟩

/-- The actual global recurrence's literal exponent on a duplicated
outer starting word is precisely the original interval potential. -/
theorem actualLiteralOuter_global_start_bound
    (ctx:ActualLiteralNamedContext E d N) (base:ℕ) (hbase:base≤N)
    (sep dmin dmax GM GA c:ℝ) (mOrder Ncap:ℕ)
    (η:Fin Ncap→E→ℝ) (L:Fin Ncap→(ℝ×V)≃L[ℝ] E)
    (pole:Fin Ncap→E) (T:Fin Ncap→V→ₗᵢ[ℝ] E)
    (loss:ℝ)
    (hRec:∀ x:ActualLiteralAdmissible E V d (ActualLiteralGlobalGood ctx base sep dmin dmax GM GA c mOrder Ncap η L pole T),
      ctx.fullEnergy x.val≤((2:ℝ)^N)^(2*ctx.profile x.val.frame.start-
        actualFramePotential ctx.profile ((d:ℝ)/N) ctx.q x.val.frame+loss))
    (P:List (Fin d→Bool)) (hP:P.length=base)
    (hPos:0<ctx.measure.real (SuffixParent ctx.basis ctx.origin ctx.cube P))
    (u:ActualLiteralLiftedEndpoint E V)
    (hPair:ActualLiteralPairAdmissible ctx base N base GM GA c mOrder η L pole T u u) :
    ctx.fullEnergy (.lifted base N base N 0 P P u u)≤
      ((2:ℝ)^N)^(2*ctx.profile base-intervalPotential ctx.profile ((d:ℝ)/N) (10*ctx.q) base N+loss) := by
  let x : ActualLiteralAdmissible E V d (ActualLiteralGlobalGood ctx base sep dmin dmax GM GA c mOrder Ncap η L pole T) :=
    ⟨.lifted base N base N 0 P P u u,⟨⟨hP,hP,hbase⟩,
      ActualLiteralGlobalGood.outer_lifted ctx base sep dmin dmax GM GA c mOrder Ncap η L pole T hbase P P hPos hPos u u hPair⟩⟩
  exact hRec x
end
end Falconer
