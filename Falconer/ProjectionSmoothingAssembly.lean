import Falconer.ProjectionCarrierBridge
import Falconer.ActualRadialShellLaw

/-! Tonelli joins a pointwise spatial smoothing inequality to the
actual Fourier annular convolution budget. The direction measure is
not replaced by a spatial density. -/
open Set MeasureTheory Metric
open scoped ENNReal
namespace Falconer
noncomputable section
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

def projectionSmoothingKernel (m : ℕ) (v u : V) : ℝ≥0∞ :=
  ENNReal.ofReal ((1+dist v u)⁻¹^m)

theorem projectionSmoothingKernel_measurable (m : ℕ) :
    Measurable (Function.uncurry (projectionSmoothingKernel (V:=V) m)) :=
  ((continuous_const.add (continuous_fst.dist continuous_snd)).inv₀
    (fun _ => by positivity)).pow m |>.measurable.ennreal_ofReal

theorem projectionSmoothing_tonelli (ν : Measure V) [SFinite ν]
    (F : V → ℝ≥0∞) (hF : Measurable F) (m : ℕ) (A : ℝ≥0∞)
    (hsm : ∀ v, F v ≤ A * ∫⁻ u, projectionSmoothingKernel m v u * F u) :
    ∫⁻ v, F v ∂ν ≤ A * ∫⁻ u, F u * ∫⁻ v, projectionSmoothingKernel m v u ∂ν := by
  let G : V × V → ℝ≥0∞ := fun p => projectionSmoothingKernel m p.1 p.2 * F p.2
  have hG : Measurable G := (projectionSmoothingKernel_measurable m).mul (hF.comp measurable_snd)
  calc
    _ ≤ ∫⁻ v, A * (∫⁻ u, projectionSmoothingKernel m v u * F u) ∂ν := lintegral_mono hsm
    _ = A * ∫⁻ v, (∫⁻ u, G (v,u)) ∂ν := by rw [lintegral_const_mul _ (hG.lintegral_prod_right')]
    _ = A * ∫⁻ u, ∫⁻ v, G (v,u) ∂ν := by
      congr 1
      exact (lintegral_prod _ hG.aemeasurable).symm.trans (lintegral_prod_symm _ hG.aemeasurable)
    _ = _ := by
      congr 1
      apply lintegral_congr
      intro u
      change ∫⁻ v, projectionSmoothingKernel m v u * F u ∂ν = _
      have h : Measurable (fun v : V => projectionSmoothingKernel m v u) := (projectionSmoothingKernel_measurable m).comp
        (measurable_id.prodMk measurable_const : Measurable (fun v : V => (v,u)))
      rw [lintegral_mul_const'' _ h.aemeasurable,mul_comm]

end
end Falconer
