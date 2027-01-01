import Falconer.ActualShellAHighBudget
import Falconer.ActualShellNamedAmplitude
open Set MeasureTheory Metric Filter
open scoped ENNReal
namespace Falconer
noncomputable section
variable {E H : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
  [MeasurableSpace H] [BorelSpace H]

/-- The actual A high-frequency integral for unnormalized lifted
symbols is paid by B on its unit-amplitude symbols with precisely
the fixed squared product of amplitudes and the radial factor.
The carrier and original model law are identical. -/
theorem shellActualA_raw_of_normalized_named_bound
    (p : ℝ×ℝ×E×E) (Φ : E×E→ℝ)
    (μ ν : Measure E) (X Y : Set E) {M₁ M₂ : ℝ} (hM₁ : 0<M₁) (hM₂ : 0<M₂)
    (ex ey : E→H) (ξ : H) (b₁ b₂ : E×E→ℂ)
    (d : ℕ) {P R A B : ℝ} (hP : 0<P) (hR : 0<R) (hA : 0<A) (hB : 0<B)
    (C : ℝ≥0∞)
    (hH : shellNamedH μ ν X Y M₁ M₂
      (fun z => Φ (z.1,p.1 • (p.2.2.1+p.2.1 • z.2)))
      (fun z => Φ (z.1,p.1 • (p.2.2.1+p.2.1 • (p.2.2.2+z.2))))
      (fun z => A⁻¹ • shellGraphCarrier ex ξ b₁ z)
      (fun z => B⁻¹ • shellGraphCarrier ey (-ξ) b₂ z) d P R≤C) :
    (∫⁻ r, (∫⁻ w, ‖modulatedEmbeddedEndpoint (shellModelMeasure μ X M₁) ex
      (shellCellSphereSignedMask b₁ (shellCellSpherePhase₁ p Φ)) r ξ w‖ₑ^2 ∂(volume : Measure E).toSphere)*
      (∫⁻ w, ‖modulatedEmbeddedEndpoint (shellModelMeasure ν Y M₂) ey
      (shellCellSphereSignedMask b₂ (shellCellSpherePhase₂ p Φ)) r (-ξ) w‖ₑ^2 ∂(volume : Measure E).toSphere)
      ∂(volume.withDensity (fun r => ENNReal.ofReal (graphShellBump (r/R))))) ≤
    ((ENNReal.ofReal (A*B))^2*C)/ENNReal.ofReal ((R/P)^d/R) := by
  apply shellActualA_raw_of_named_bound p Φ μ ν X Y hM₁ hM₂ ex ey ξ b₁ b₂ d hP hR
  rw [shellNamedH_unscale_positive μ ν X Y M₁ M₂ _ _ _ _ hA hB]
  exact mul_le_mul_left' hH _
end
end Falconer
