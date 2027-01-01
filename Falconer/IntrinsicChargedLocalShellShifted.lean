import Falconer.SmoothPatchIntrinsicMixedDiffuseChargedAC
import Falconer.SmoothPatchIntrinsicChargedOriginalAC
import Falconer.ActualShiftedPhysicalMaskScale

open Set Metric MeasureTheory Filter ChartedSpace
open scoped Topology ContDiff InnerProductSpace Manifold NNReal ENNReal
namespace Falconer
noncomputable section
def IntrinsicChargedLocalShellShifted {E : Type} [MetricSpace E] [Zero E] [MeasurableSpace E]
    (D : E×E→ℝ) (w : E→E→E) (r s S σ nθ : ℝ) : Prop :=
∀ (μ' ν' : Measure E) [IsProbabilityMeasure μ'] [IsProbabilityMeasure ν']
        (A B : Set E), IsCompact A → IsCompact B → Disjoint A B →
        A⊆ball (0:E) r → B⊆ball (0:E) r →
        ContinuousOn D (A×ˢB) → (∀ p∈A×ˢB,0<D p) →
        μ' Aᶜ=0 → ν' Bᶜ=0 → FrostmanBound μ' s → FrostmanBound ν' s →
        ∀ Gs : ℕ→Set (E×E),
        (∀ N,MeasurableSet (Gs N) ∧ Gs N⊆A×ˢB ∧
          radialCapEstimate (radialOriginalPinTest μ' ν' w (fun y x=>w x y)) (Gs N) S σ N) →
        ∀ (α : Measure ℝ) [hαf : IsFiniteMeasure α] (β : ℕ→Measure ℝ)
          [hβf : ∀ N,IsFiniteMeasure (β N)],
        α=(((μ'.prod ν').restrict (A×ˢB)).withDensity
              (fun p=>ENNReal.ofReal ((D p)^(-nθ/2)))).map D →
        (∀ N,β N=(((μ'.prod ν').restrict (Gs N)).withDensity
              (fun p=>ENNReal.ofReal ((D p)^(-nθ/2)))).map D) →
        (∃ C e : ℝ,0≤C ∧ 0<e ∧ ∀ N,
            (α.toSignedMeasure-(β N).toSignedMeasure).totalVariation univ≤
              ENNReal.ofReal (C*((2:ℝ)^N)^(-e))) →
        SmoothPatchPreparedMaskShell
          (((μ'.prod ν').restrict (A×ˢB)).withDensity
            (fun p=>ENNReal.ofReal ((shiftedPhysicalDistance D p)^(-nθ/2)))) (shiftedPhysicalDistance D) Gs

theorem intrinsicChargedLocalShellShifted_mono {E : Type} [MetricSpace E] [Zero E] [MeasurableSpace E]
    (D : E×E→ℝ) (w : E→E→E) {r r' s S σ nθ : ℝ} (hr : r'≤r)
    (h : IntrinsicChargedLocalShellShifted D w r s S σ nθ) :
    IntrinsicChargedLocalShellShifted D w r' s S σ nθ := by
  intro μ ν iμ iν A B hA hB hdis hAr hBr hD hDp hμ hν hFμ hFν
  exact h μ ν A B hA hB hdis (hAr.trans (ball_subset_ball hr)) (hBr.trans (ball_subset_ball hr))
    hD hDp hμ hν hFμ hFν
end
end Falconer
