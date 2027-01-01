import Falconer.SmoothPatchSharedCommonAngle
import Falconer.SmoothPatchTransverseSpectralData
open Set Metric Filter MeasureTheory
open scoped Topology ContDiff InnerProductSpace ENNReal
namespace Falconer
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [CompleteSpace E] [MeasurableSpace E]
set_option maxHeartbeats 1500000 in
/-- Same genuine shared log collar and maximal angular phase. The
unit touching conditions on every endpoint are derived from the
actual critical values of the same jointly smooth Φ. -/
theorem smoothPatch_shared_angle_spectral_data
    (G : E → E →L[ℝ] E) (Log W : E × E → E)
    (D Φ : E × E → ℝ) (O U : Set E) (hO : IsOpen O) (hU : IsOpen U)
    (hG : ContDiffOn ℝ ∞ G U) (hp : ∀ x ∈ U, ∀ v ≠ 0, 0 < ⟪G x v,v⟫_ℝ)
    (hΦ : ContDiffOn ℝ ∞ Φ (O ×ˢ U)) (hSphere : ∀ q : E, ‖q‖ = 1 → q ∈ O)
    (Z : Set E) (hZU : Z ⊆ U)
    (hAll : ∀ x ∈ Z, ∀ y ∈ Z, ∀ q : E, ‖q‖ = 1 → Φ (q,y)-Φ (q,x) ≤ D (x,y))
    (V : Set (E × E)) (hV : IsOpen V) (hSwap : MapsTo Prod.swap V V)
    (hLog : ContDiffOn ℝ ∞ Log V)
    (hD : Measurable D)
    (hLaw : ∀ p ∈ V, D p = coordinateMetricSpeed G p.2 (Log (p.2,p.1)))
    (hpos : ∀ p ∈ V, 0 < coordinateMetricSpeed G p.1 (Log p))
    (hRev : ∀ p ∈ V, Log (p.2,p.1) = -W p)
    (hGauss : ∀ p ∈ V, HasFDerivAt
      (fun z => coordinateMetricSpeed G p.1 (Log (p.1,z)))
      (innerSL ℝ (G p.2 ((coordinateMetricSpeed G p.1 (Log p))⁻¹ • W p))) p.2)
    (hUnit : ∀ p ∈ V, ⟪G p.2 ((coordinateMetricSpeed G p.1 (Log p))⁻¹ • W p),
      (coordinateMetricSpeed G p.1 (Log p))⁻¹ • W p⟫_ℝ = 1)
    (A B : Set E) (hA : IsCompact A) (hB : IsCompact B)
    (hAZ : A ⊆ interior Z) (hBZ : B ⊆ interior Z) (hABV : A ×ˢ B ⊆ V)
    (w : E → E → E)
    (hW : ∀ x y, (x,y) ∈ A ×ˢ B ∪ B ×ˢ A →
      ‖w x y‖ = 1 ∧ D (x,y) = Φ (w x y,y)-Φ (w x y,x))
    (μ ν : Measure E) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    [BorelSpace E]
    (hμ : μ Aᶜ = 0) (hν : ν Bᶜ = 0)
    (S σ n : ℝ) (hS : 0 ≤ S) (hσ : 0 < σ) (hn : 0 ≤ n)
    (havail : radialAvailable (μ.prod ν) (radialOriginalPinTest μ ν
      (radialLogDirection Log) (radialLogDirection Log)) (A ×ˢ B) S) :
    ∃ a b : ℝ, 0 < a ∧ a ≤ b ∧
    ∃ e > (0:ℝ), ∃ C ≥ (0:ℝ), ∃ Gs : ℕ → Set (E × E),
    ∃ α : Measure ℝ, ∃ hαf : IsFiniteMeasure α,
    ∃ β : ℕ → Measure ℝ, ∃ hβf : ∀ N, IsFiniteMeasure (β N),
      let wgt := fun p : E × E => ENNReal.ofReal ((D p)^(-n/2))
      α = (((μ.prod ν).restrict (A ×ˢ B)).withDensity wgt).map D ∧
      0 < α univ ∧ (∀ᵐ y ∂α, y ∈ Icc a b) ∧
      ∀ N, MeasurableSet (Gs N) ∧ Gs N ⊆ A ×ˢ B ∧
        radialCapEstimate (radialOriginalPinTest μ ν w w) (Gs N) S σ N ∧
        β N = (((μ.prod ν).restrict (Gs N)).withDensity wgt).map D ∧
        (α.toSignedMeasure-(β N).toSignedMeasure).totalVariation univ ≤
          ENNReal.ofReal (C*((2:ℝ)^N)^(-e)) := by
  have hcap := smoothPatch_common_angle_from_shared_collar G Log W D Φ O U hO hU hG hp hΦ
    hSphere Z hZU hAll V hV hSwap hLaw hpos hRev hGauss hUnit A B hA hB hAZ hBZ hABV w hW μ ν S hS havail
  have hDcont : ContinuousOn D (A ×ˢ B) := by
    have hLog' : ContinuousOn (fun p : E × E => Log (p.2,p.1)) (A ×ˢ B) :=
      hLog.continuousOn.comp (continuous_snd.prodMk continuous_fst).continuousOn
        (fun p hp => hSwap (hABV hp))
    have hG' : ContinuousOn (fun p : E × E => G p.2) (A ×ˢ B) :=
      hG.continuousOn.comp continuous_snd.continuousOn
        (fun p hp => hZU (interior_subset (hBZ hp.2)))
    apply (((hG'.clm_apply hLog').inner hLog').sqrt).congr
    intro p hp
    exact hLaw p (hABV hp)
  have hDpos : ∀ p ∈ A ×ˢ B, 0 < D p := fun p hp => by
    rw [hLaw p (hABV hp)]
    exact hpos _ (hSwap (hABV hp))
  exact smoothPatch_transverse_spectral_data μ ν A B hA hB hμ hν D hD hDcont hDpos w S σ n hσ hn hcap

end Falconer
