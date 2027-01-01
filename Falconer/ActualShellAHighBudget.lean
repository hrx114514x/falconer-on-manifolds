import Falconer.ActualNamedShellH
import Falconer.ActualShellPositiveLaw
import Falconer.ActualShellAtoGraph

open Set MeasureTheory Metric Filter
open scoped ENNReal
namespace Falconer
noncomputable section
variable {E H : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
  [MeasurableSpace H] [BorelSpace H]

/-- Model normalization of both endpoint measures is a single
scalar normalization of the original restricted pair law. -/
theorem shellModelMeasure_prod (μ ν : Measure E) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (X Y : Set E) (M₁ M₂ : ℝ) :
    (shellModelMeasure μ X M₁).prod (shellModelMeasure ν Y M₂) =
      (ENNReal.ofReal M₁⁻¹*ENNReal.ofReal M₂⁻¹) • ((μ.restrict X).prod (ν.restrict Y)) := by
  letI := shellModelMeasure_finite μ X M₁
  letI := shellModelMeasure_finite ν Y M₂
  ext s hs
  rw [Measure.prod_apply hs,Measure.smul_apply,Measure.prod_apply hs,smul_eq_mul]
  change (∫⁻ x, (ENNReal.ofReal M₂⁻¹ • ν.restrict Y) (Prod.mk x ⁻¹' s)
    ∂(ENNReal.ofReal M₁⁻¹ • μ.restrict X)) = _
  simp_rw [Measure.smul_apply,smul_eq_mul]
  rw [lintegral_smul_measure,smul_eq_mul,lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,mul_assoc]

/-- The actual positive pair target of A uses the original restricted
measures and model mass exactly, hence equals the Fourier transform
of the same weighted distance law used by the positive state. -/
theorem shellActualA_target_positive_law (μ ν : Measure E) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (X Y : Set E) (D : E×E→ℝ) (b : E×E→ℝ)
    (hD : Measurable D) (hb : Measurable b) (n : ℕ)
    {P M₁ M₂ : ℝ} (hP : 0<P) (hM₁ : 0<M₁) (hM₂ : 0<M₂)
    (hbound : ∀ᵐ z ∂(μ.restrict X).prod (ν.restrict Y), 0≤D z ∧ 0≤b z) (r : ℝ) :
    shellPhysicalTargetAggregate (shellModelMeasure μ X M₁) (shellModelMeasure ν Y M₂)
      D (fun z => (b z:ℂ)) n P r =
      ∫ y, realPhaseExp r y ∂shellPositiveDistanceLaw (μ.restrict X) (ν.restrict Y) D b n P M₁ M₂ := by
  rw [shellPositiveDistanceLaw_transform (μ.restrict X) (ν.restrict Y) D b hD hb n hP hM₁ hM₂ hbound]
  unfold shellPhysicalTargetAggregate
  rw [shellModelMeasure_prod,integral_smul_measure,ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (inv_nonneg.mpr hM₁.le),ENNReal.toReal_ofReal (inv_nonneg.mpr hM₂.le),Complex.real_smul]
  push_cast
  rw [div_eq_mul_inv,mul_inv_rev]
  ring

/-- The named high-frequency bound supplies the *raw* A angular
integral with precisely the radial normalization removed. -/
theorem shellActualA_raw_of_named_bound
    (p : ℝ×ℝ×E×E) (Φ : E×E→ℝ)
    (μ ν : Measure E) (X Y : Set E) {M₁ M₂ : ℝ} (hM₁ : 0<M₁) (hM₂ : 0<M₂)
    (ex ey : E→H) (ξ : H) (b₁ b₂ : E×E→ℂ)
    (d : ℕ) {P R : ℝ} (hP : 0<P) (hR : 0<R) (C : ℝ≥0∞)
    (hH : shellNamedH μ ν X Y M₁ M₂
      (fun z => Φ (z.1,p.1 • (p.2.2.1+p.2.1 • z.2)))
      (fun z => Φ (z.1,p.1 • (p.2.2.1+p.2.1 • (p.2.2.2+z.2))))
      (shellGraphCarrier ex ξ b₁) (shellGraphCarrier ey (-ξ) b₂) d P R≤C) :
    (∫⁻ r, (∫⁻ w, ‖modulatedEmbeddedEndpoint (shellModelMeasure μ X M₁) ex
      (shellCellSphereSignedMask b₁ (shellCellSpherePhase₁ p Φ)) r ξ w‖ₑ^2 ∂(volume : Measure E).toSphere)*
      (∫⁻ w, ‖modulatedEmbeddedEndpoint (shellModelMeasure ν Y M₂) ey
      (shellCellSphereSignedMask b₂ (shellCellSpherePhase₂ p Φ)) r (-ξ) w‖ₑ^2 ∂(volume : Measure E).toSphere)
      ∂(volume.withDensity (fun r => ENNReal.ofReal (graphShellBump (r/R))))) ≤
    C/ENNReal.ofReal ((R/P)^d/R) := by
  apply (ENNReal.le_div_iff_mul_le (Or.inl (by positivity)) (Or.inl ENNReal.ofReal_ne_top)).mpr
  rw [mul_comm, shellNamedH_from_actual_sphere p Φ μ ν X Y hM₁ hM₂ ex ey ξ b₁ b₂ d P R]
  exact hH

/-- The same exact normalization cancels in A's final coefficient,
leaving only the fixed geometric prefactor. -/
theorem shellActualA_named_coeff_cancel (n : ℕ) {R P : ℝ} (hR : 0<R) (hP : 0<P)
    (tags sep geom gnom C : ℝ≥0∞) :
    ENNReal.ofReal ((2:ℝ)^n*((R/P)^(n+1)/R))*
      (2*(tags^2*(sep^2*(geom^2*(gnom^2*(C/ENNReal.ofReal ((R/P)^(n+1)/R))))))) =
      ENNReal.ofReal ((2:ℝ)^n)*
      (2*(tags^2*(sep^2*(geom^2*(gnom^2*C))))) := by
  let f := ENNReal.ofReal ((R/P)^(n+1)/R)
  rw [ENNReal.ofReal_mul (by positivity : 0≤(2:ℝ)^n)]
  change ENNReal.ofReal ((2:ℝ)^n)*f*(2*(tags^2*(sep^2*(geom^2*(gnom^2*(C/f))))))=_
  have hf : f≠0 := ENNReal.ofReal_ne_zero_iff.mpr (by positivity)
  have hf' : f≠∞ := ENNReal.ofReal_ne_top
  calc
    _ = ENNReal.ofReal ((2:ℝ)^n)*(2*(tags^2*(sep^2*(geom^2*(gnom^2*(f*(C/f))))))) := by ac_rfl
    _ = _ := by rw [ENNReal.mul_div_cancel hf hf']

end
end Falconer
