import Falconer.ActualNamedShellH
open Set MeasureTheory Metric Filter
open scoped ENNReal
namespace Falconer
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Original model normalization commutes exactly with a measurable
affine coordinate change. In particular the normalized A measures
are still literal original model-normalized restrictions. -/
theorem shellModelMeasure_map_equiv (ρ : Measure E) (F : E≃ᵐ E) (X : Set E) (M : ℝ) :
    (shellModelMeasure ρ X M).map F = shellModelMeasure (ρ.map F) (F '' X) M := by
  unfold shellModelMeasure
  rw [Measure.map_smul,F.restrict_map,F.injective.preimage_image]

/-- Exact endpoint transform under any measurable coordinate bijection.
The old symbol, phase and original model normalization are merely
pulled back, and no new restriction or probability is introduced. -/
theorem shellNearTransform_map_equiv (ρ : Measure E) (F : E≃ᵐ E) (X : Set E) {M : ℝ} (hM : 0<M)
    (Φ : E×E→ℝ) (b : E×E→ℂ) (hΦ : Measurable Φ) (hb : Measurable b)
    (r : ℝ) (w : sphere (0:E) 1) :
    nearShellTransform (ρ.map F) (F '' X) M
      (fun z : (ℝ×sphere (0:E) 1)×E => z.1.1*Φ (z.1.2,F.symm z.2))
      (fun z : (ℝ×sphere (0:E) 1)×E => b (F.symm z.2,z.1.2)) (r,w) =
    nearShellTransform ρ X M
      (fun z : (ℝ×sphere (0:E) 1)×E => z.1.1*Φ (z.1.2,z.2))
      (fun z : (ℝ×sphere (0:E) 1)×E => b (z.2,z.1.2)) (r,w) := by
  rw [←shellModelMeasure_nearShellTransform (ρ.map F) (F '' X) hM (fun z=>Φ (z.1,F.symm z.2))
    (fun z=>b (F.symm z.1,z.2)) r w,
    ←shellModelMeasure_nearShellTransform ρ X hM Φ b r w,←shellModelMeasure_map_equiv]
  let f := fun z:E=>realPhaseExp r (Φ (w,F.symm z))*b (F.symm z,w)
  have hf : Measurable f := by
    unfold f realPhaseExp
    apply Measurable.mul
    · apply Complex.continuous_exp.measurable.comp
      exact ((Complex.continuous_ofReal.measurable.comp
        (measurable_const.mul (hΦ.comp (measurable_const.prodMk F.symm.measurable)))).mul_const _)
    · exact hb.comp (F.symm.measurable.prodMk measurable_const)
  rw [integral_map F.measurable.aemeasurable hf.aestronglyMeasurable]
  apply integral_congr_ae
  filter_upwards with x
  simp [f]

/-- A's normalized parent coordinates and B's physical original
parent coordinates have exactly the same named angular energy. -/
theorem shellNamedH_map_equiv (μ ν : Measure E) (F G : E≃ᵐ E) (X Y : Set E)
    {M₁ M₂ : ℝ} (hM₁ : 0<M₁) (hM₂ : 0<M₂) (Φ₁ Φ₂ : E×E→ℝ) (b₁ b₂ : E×E→ℂ)
    (hΦ₁ : Measurable Φ₁) (hΦ₂ : Measurable Φ₂) (hb₁ : Measurable b₁) (hb₂ : Measurable b₂)
    (d : ℕ) (P R : ℝ) :
    shellNamedH (μ.map F) (ν.map G) (F '' X) (G '' Y) M₁ M₂
      (fun z=>Φ₁ (z.1,F.symm z.2)) (fun z=>Φ₂ (z.1,G.symm z.2))
      (fun z=>b₁ (F.symm z.1,z.2)) (fun z=>b₂ (G.symm z.1,z.2)) d P R =
    shellNamedH μ ν X Y M₁ M₂ Φ₁ Φ₂ b₁ b₂ d P R := by
  unfold shellNamedH
  congr 1
  apply lintegral_congr
  intro r
  congr 1
  · apply lintegral_congr
    intro w
    rw [shellNearTransform_map_equiv μ F X hM₁ Φ₁ b₁ hΦ₁ hb₁ r w]
  · apply lintegral_congr
    intro w
    rw [shellNearTransform_map_equiv ν G Y hM₂ Φ₂ b₂ hΦ₂ hb₂ r w]
end
end Falconer
