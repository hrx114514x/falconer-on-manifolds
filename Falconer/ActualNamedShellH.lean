import Falconer.ActualShellSphereTag
import Falconer.ActualGraphRejectionIntegral
import Falconer.ActualNearShellTransform

open Set MeasureTheory Filter Metric
open scoped ENNReal InnerProductSpace ComplexConjugate
namespace Falconer
noncomputable section
variable {E H : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
  [MeasurableSpace H] [BorelSpace H]

/-- The manuscript's original model-normalized angular state at
physical depth a and radial depth v. Each endpoint uses its own
full-sphere integral and the same original class restriction. -/
def shellNamedH (μ ν : Measure E) (X Y : Set E) (M₁ M₂ : ℝ)
    (Φ₁ Φ₂ : E×E→ℝ) (b₁ b₂ : E×E→ℂ) (d : ℕ) (P R : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal ((R/P)^d/R) *
    ∫⁻ r, (∫⁻ w : sphere (0:E) 1, ‖nearShellTransform μ X M₁
      (fun z : (ℝ×sphere (0:E) 1)×E => z.1.1*Φ₁ (z.1.2,z.2))
      (fun z : (ℝ×sphere (0:E) 1)×E => b₁ (z.2,z.1.2)) (r,w)‖ₑ^2 ∂(volume : Measure E).toSphere) *
      (∫⁻ w : sphere (0:E) 1, ‖nearShellTransform ν Y M₂
      (fun z : (ℝ×sphere (0:E) 1)×E => z.1.1*Φ₂ (z.1.2,z.2))
      (fun z : (ℝ×sphere (0:E) 1)×E => b₂ (z.2,z.1.2)) (r,w)‖ₑ^2 ∂(volume : Measure E).toSphere)
      ∂(volume.withDensity (fun r => ENNReal.ofReal (graphShellBump (r/R))))

/-- Normalize exactly by the model mass of the original cell, without
changing its symbol or renormalizing the retained test subset. -/
def shellModelMeasure (μ : Measure E) (X : Set E) (M : ℝ) : Measure E :=
  ENNReal.ofReal M⁻¹ • μ.restrict X

theorem shellModelMeasure_finite (μ : Measure E) [IsFiniteMeasure μ] (X : Set E) (M : ℝ) :
    IsFiniteMeasure (shellModelMeasure μ X M) := by
  constructor
  rw [shellModelMeasure,Measure.smul_apply,smul_eq_mul]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)

theorem shellModelMeasure_nearShellTransform
    (μ : Measure E) (X : Set E) {M : ℝ} (hM : 0<M)
    (Φ : E×E→ℝ) (b : E×E→ℂ) (r : ℝ) (w : sphere (0:E) 1) :
    (∫ x, realPhaseExp r (Φ (w,x))*b (x,w) ∂shellModelMeasure μ X M) =
      nearShellTransform μ X M
        (fun z : (ℝ×sphere (0:E) 1)×E => z.1.1*Φ (z.1.2,z.2))
        (fun z : (ℝ×sphere (0:E) 1)×E => b (z.2,z.1.2)) (r,w) := by
  unfold shellModelMeasure nearShellTransform nearShellIntegrand
  rw [integral_smul_measure,ENNReal.toReal_ofReal (inv_nonneg.mpr hM.le),Complex.real_smul,Complex.ofReal_inv]
  rfl

/-- Negative physical endpoint phase and arbitrary Fourier-carrier
modulation, as in the actual A theorem, are exactly a positive
eikonal state with a separate conjugated spatial multiplier. -/
theorem shellModelMeasure_signed_modulation
    (μ : Measure E) (X : Set E) {M : ℝ} (hM : 0<M)
    (ex : E→H) (ξ : H) (Φ : E×E→ℝ) (b : E×E→ℂ)
    (r : ℝ) (w : sphere (0:E) 1) :
    ‖modulatedEmbeddedEndpoint (shellModelMeasure μ X M) ex
      (shellCellSphereSignedMask b (fun z => star (realPhaseExp z.1.1 (Φ (z.1.2,z.2))))) r ξ w‖ₑ =
    ‖nearShellTransform μ X M
      (fun z : (ℝ×sphere (0:E) 1)×E => z.1.1*Φ (z.1.2,z.2))
      (fun z : (ℝ×sphere (0:E) 1)×E => star (endpointChar ξ (ex z.2)*b (z.2,z.1.2))) (r,w)‖ₑ := by
  let b' := fun z : E×E => star (endpointChar ξ (ex z.1)*b z)
  have h := shellModelMeasure_nearShellTransform μ X hM Φ b' r w
  rw [← h]
  unfold modulatedEmbeddedEndpoint shellCellSphereSignedMask
  simp_rw [← ofReal_norm_eq_enorm]
  congr 1
  rw [← norm_star]
  change ‖conj (∫ x, endpointChar ξ (ex x)*(b (x,w)*star (realPhaseExp r (Φ (w,x))))
    ∂shellModelMeasure μ X M)‖ = _
  rw [← integral_conj]
  congr 1
  apply integral_congr_ae
  filter_upwards with x
  change star (endpointChar ξ (ex x)*(b (x,(w:E))*star (realPhaseExp r (Φ (w,x))))) = _
  simp only [b',star_mul,star_star]
  ring

/-- Exact extraction of the named state from the modulated full
sphere energy which is used in (A). The modulation is a separate
spatial multiplier of modulus one. -/
theorem shellNamedH_from_actual_sphere
    (p : ℝ×ℝ×E×E) (Φ : E×E→ℝ)
    (μ ν : Measure E) (X Y : Set E) {M₁ M₂ : ℝ} (hM₁ : 0<M₁) (hM₂ : 0<M₂)
    (ex ey : E→H) (ξ : H) (b₁ b₂ : E×E→ℂ) (d : ℕ) (P R : ℝ) :
    ENNReal.ofReal ((R/P)^d/R)*
      (∫⁻ r, (∫⁻ w, ‖modulatedEmbeddedEndpoint (shellModelMeasure μ X M₁) ex
        (shellCellSphereSignedMask b₁ (shellCellSpherePhase₁ p Φ)) r ξ w‖ₑ^2 ∂(volume : Measure E).toSphere)*
        (∫⁻ w, ‖modulatedEmbeddedEndpoint (shellModelMeasure ν Y M₂) ey
        (shellCellSphereSignedMask b₂ (shellCellSpherePhase₂ p Φ)) r (-ξ) w‖ₑ^2 ∂(volume : Measure E).toSphere)
        ∂(volume.withDensity (fun r => ENNReal.ofReal (graphShellBump (r/R))))) =
      shellNamedH μ ν X Y M₁ M₂
        (fun z => Φ (z.1,p.1 • (p.2.2.1+p.2.1 • z.2)))
        (fun z => Φ (z.1,p.1 • (p.2.2.1+p.2.1 • (p.2.2.2+z.2))))
        (fun z => star (endpointChar ξ (ex z.1)*b₁ z))
        (fun z => star (endpointChar (-ξ) (ey z.1)*b₂ z)) d P R := by
  unfold shellNamedH
  congr 1
  apply lintegral_congr
  intro r
  congr 1
  · apply lintegral_congr
    intro w
    exact congrArg (fun x : ℝ≥0∞ => x^2) (shellModelMeasure_signed_modulation μ X hM₁ ex ξ
      (fun z => Φ (z.1,p.1 • (p.2.2.1+p.2.1 • z.2))) b₁ r w)
  · apply lintegral_congr
    intro w
    exact congrArg (fun x : ℝ≥0∞ => x^2) (shellModelMeasure_signed_modulation ν Y hM₂ ey (-ξ)
      (fun z => Φ (z.1,p.1 • (p.2.2.1+p.2.1 • (p.2.2.2+z.2)))) b₂ r w)

theorem shellNamedH_dyadic_factor (a v d : ℕ) (hav : a≤v) :
    ((2:ℝ)^v/(2:ℝ)^a)^d/(2:ℝ)^v = (2:ℝ)^(d*(v-a))/(2:ℝ)^v := by
  have he : (2:ℝ)^v/(2:ℝ)^a = (2:ℝ)^(v-a) := by
    rw [← Nat.sub_add_cancel hav,pow_add,mul_div_cancel_right₀ _ (by positivity)]
    congr 1
    omega
  rw [he,←pow_mul,Nat.mul_comm]

end
end Falconer
