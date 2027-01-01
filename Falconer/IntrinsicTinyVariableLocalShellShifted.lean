import Falconer.ActualPositivePreparedVariableWeightedMask
import Falconer.RadialActualBootstrap
import Falconer.Frostman
import Falconer.ActualShiftedPhysicalMaskScale
open Set MeasureTheory Metric
open scoped ENNReal
namespace Falconer
noncomputable section
/-- The actual analytic estimate is only required on a tiny separated
pair of original normalized compact endpoint laws. Arbitrary literal
finite rectangle masks are permitted, with their original cardinal
budget and original unweighted deficit. No plate reconstruction or
retagging is demanded inside an analytic shell. -/
def IntrinsicTinyVariableLocalShellShifted {E:Type*} [MetricSpace E] [Zero E] [MeasurableSpace E]
    (D:E×E→ℝ) (w:E→E→E) (r s S σ rectBudget:ℝ) (nθ:ℕ) : Prop :=
  ∀ (μ ν:Measure E) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (A B:Set E) (x y:E) (R:ℝ),0<R → x∈A → y∈B →
    A⊆closedBall x R → B⊆closedBall y R → 16*R≤dist x y →
    IsCompact A → IsCompact B → Disjoint A B →
    A⊆ball (0:E) r → B⊆ball (0:E) r →
    ContinuousOn D (A×ˢB) → (∀ p∈A×ˢB,0<D p) →
    μ Aᶜ=0 → ν Bᶜ=0 → FrostmanBound μ s → FrostmanBound ν s →
    ∀ (I:Type) (idx:ℕ→Finset I) (X Y:ℕ→I→Set E),
      (∀ N,(idx N).card≤((2:ℝ)^N)^rectBudget) →
      (∀ N i,i∈idx N→MeasurableSet (X N i) ∧ MeasurableSet (Y N i)) →
      (∀ N i,i∈idx N→∀ j,j∈idx N→i≠j→Disjoint (X N i×ˢY N i) (X N j×ˢY N j)) →
      let ΓN := fun N=>⋃ i∈idx N,X N i×ˢY N i
      (∀ N,ΓN N⊆A×ˢB) →
      ∀ G:ℕ→Set (E×E),
        (∀ N,MeasurableSet (G N) ∧ G N⊆ΓN N ∧
          radialCapEstimate (radialOriginalPinTest μ ν w (fun y x=>w x y)) (G N) S σ N) →
        (∃ K e:ℝ,0≤K ∧ 0<e ∧ ∀ N,
          (μ.prod ν) (ΓN N\G N)≤ENNReal.ofReal (K*((2:ℝ)^N)^(-e))) →
        ActualVariablePreparedMaskShell (μ.prod ν) (shiftedPhysicalDistance D) nθ ΓN G
end
end Falconer
