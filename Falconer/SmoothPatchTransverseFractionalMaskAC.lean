import Falconer.SmoothPatchTransverseOriginalAC
import Falconer.SmoothPatchFractionalMaskTV
import Falconer.ActualChargedTransfer
open Set Metric MeasureTheory Filter
open scoped ENNReal
namespace Falconer
noncomputable section
/-- The true full-rectangle target and the actual fractional
prepared masks. The full-test good set K_N may be smaller than the
cap-retained G_N; it is only K_N on which the actual mask is required
to be one. The analytic input is the masked shell, not the shell of
the discontinuous cap-indicator approximation. -/
theorem smoothPatch_transverse_fractional_mask_AC
    {E : Type*} [MetricSpace E] [MeasurableSpace E] [BorelSpace E]
    (μ ν : Measure E) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (A B : Set E) (hA : IsCompact A) (hB : IsCompact B)
    (hμ : μ Aᶜ=0) (hν : ν Bᶜ=0)
    (D : E×E→ℝ) (hD : Measurable D)
    (w : E×E→ℝ≥0∞) (hw : Measurable w) (hwpos : ∀ p∈A×ˢB,w p≠0)
    (m : Measure (E×E)) [IsFiniteMeasure m]
    (hm : m=((μ.prod ν).restrict (A×ˢB)).withDensity w)
    {a b : ℝ} (hSupport : ∀ᵐ y ∂m.map D,y∈Icc a b)
    (K : ℕ→Set (E×E)) (hK : ∀ N,MeasurableSet (K N))
    (mask : ℕ→E×E→ℝ≥0∞)
    (hmask : ∀ N,Measurable (mask N)) (hmask1 : ∀ N p,mask N p≤1)
    (hplateau : ∀ N p,p∈K N→mask N p=1)
    {C e : ℝ} (hC : 0≤C) (he : 0<e)
    (hRate : ∀ N,m (K N)ᶜ≤ENNReal.ofReal (C*((2:ℝ)^N)^(-e)))
    (hShell : ∃ H γ : ℝ,0≤H ∧ 0<γ ∧ ∀ n : ℕ,let R := (2:ℝ)^(n+1)
      (∫⁻ r in Icc (R/2) (2*R),
        ENNReal.ofReal (‖spatialMeasureFourier ((m.withDensity (mask (n+1))).map D) r‖^2))≤
        ENNReal.ofReal (H*R^(-γ))) :
    (μ.prod ν).map D≪volume := by
  let α := m.map D
  let β := fun N => (m.withDensity (mask N)).map D
  letI : ∀ N,IsFiniteMeasure (m.withDensity (mask N)) :=
    fun N=>charged_bounded_density_finite m (mask N) 1 ENNReal.one_lt_top (hmask1 N)
  letI : ∀ N,IsFiniteMeasure (β N) := by intro N; dsimp [β]; infer_instance
  refine smoothPatch_transverse_original_AC_of_shell μ ν A B hA hB hμ hν D hD w hw hwpos α β
    (by dsimp [α]; rw [hm]) hC he hSupport ?_ hShell
  intro N
  exact (smoothPatch_fractional_mask_tv m D hD (K N) (hK N) (mask N) (hmask N) (hmask1 N) (hplateau N)).trans (hRate N)
end
end Falconer
