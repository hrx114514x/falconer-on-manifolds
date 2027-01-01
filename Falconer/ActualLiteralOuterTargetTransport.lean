import Falconer.ActualLiteralOuterLiftRepresentation
import Falconer.ActualNamedShellCoordinate
import Falconer.ActualLowNamedNormalizedABridge
open Set MeasureTheory Metric
open scoped ENNReal ContDiff
namespace Falconer
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E] {d N:ℕ}
/-- Outer model mass zero exponent means exactly no normalization
or restriction loss when pushing the original class law into A. -/
theorem actualLiteralOuter_model_map_root
    (ctx:ActualLiteralNamedContext E d N) (F:E≃ᵐ E) (K:Set E)
    (hK:∀ᵐ x ∂ctx.measure,x∈K) (hM:ctx.mass 0=1) :
    shellModelMeasure (ctx.measure.map F.symm) (F.symm '' K) (ctx.mass 0)=ctx.measure.map F.symm := by
  rw [←shellModelMeasure_map_equiv]
  simp [shellModelMeasure,hM,Measure.restrict_eq_self_of_ae_mem hK]
/-- Exact transport of the genuine outer A target with two different
classes and independently bounded rectangle multipliers; no
conditioning on selected fibres and no parent distance power
changes. The physical target is at P=1 after scale cancellation. -/
theorem actualLiteralOuter_target_transport
    (ctx₁ ctx₂:ActualLiteralNamedContext E d N)
    [IsFiniteMeasure ctx₁.measure] [IsFiniteMeasure ctx₂.measure]
    (c i n:ℕ) (F G:E≃ᵐ E) (p:ℝ×ℝ×E×E)
    (K₁ K₂:Set E) (hK₁:∀ᵐ x ∂ctx₁.measure,x∈K₁) (hK₂:∀ᵐ x ∂ctx₂.measure,x∈K₂)
    (hM₁:ctx₁.mass 0=1) (hM₂:ctx₂.mass 0=1)
    (m₁ m₂:E→ℂ) (hm₁:Measurable m₁) (hm₂:Measurable m₂)
    (D:E×E→ℝ) (w:E×E→DirectionSphere E)
    (Dframe:FixedFrameMorseParameter E→ℝ) (w₀:FixedFrameMorseParameter E→E)
    (hDframe:Measurable Dframe) (hw₀:Measurable w₀)
    (hgeom:∀ᵐ z ∂ctx₁.measure.prod ctx₂.measure,
      let f := shellCellFrame p (F.symm z.1,G.symm z.2)
      Dframe f=D z ∧ w₀ f=(w z:E)) (r:ℝ) :
    let μ := shellModelMeasure (ctx₁.measure.map F.symm) (F.symm '' K₁) (ctx₁.mass 0)
    let ν := shellModelMeasure (ctx₂.measure.map G.symm) (G.symm '' K₂) (ctx₂.mass 0)
    let a₁ := fun z:E×E=>m₁ (F z.1)*(actualOuterPhysicalEndpointMask N ctx₁.basis ctx₁.origin ctx₁.cube
      ctx₁.profile ctx₁.q c i ctx₁.tests ctx₁.pole (F z.1,z.2):ℂ)
    let a₂ := fun z:E×E=>m₂ (G z.1)*(actualOuterPhysicalEndpointMask N ctx₂.basis ctx₂.origin ctx₂.cube
      ctx₂.profile ctx₂.q c i ctx₂.tests ctx₂.pole (G z.1,z.2):ℂ)
    shellPhysicalTargetAggregate ctx₁.measure ctx₂.measure D
      (fun z=>m₁ z.1*star (m₂ z.2)*
        ((actualOuterPhysicalEndpointMask N ctx₁.basis ctx₁.origin ctx₁.cube ctx₁.profile ctx₁.q c i ctx₁.tests ctx₁.pole (z.1,w z):ℂ)*
         (actualOuterPhysicalEndpointMask N ctx₂.basis ctx₂.origin ctx₂.cube ctx₂.profile ctx₂.q c i ctx₂.tests ctx₂.pole (z.2,w z):ℂ))) n 1 r =
    shellPhysicalTargetAggregate μ ν (fun z=>Dframe (shellCellFrame p z))
      (fun z=>a₁ (z.1,w₀ (shellCellFrame p z))*star (a₂ (z.2,w₀ (shellCellFrame p z)))) n 1 r := by
  dsimp only
  rw [actualLiteralOuter_model_map_root ctx₁ F K₁ hK₁ hM₁,actualLiteralOuter_model_map_root ctx₂ G K₂ hK₂ hM₂]
  let a₁ := fun z:E×E=>m₁ (F z.1)*(actualOuterPhysicalEndpointMask N ctx₁.basis ctx₁.origin ctx₁.cube
      ctx₁.profile ctx₁.q c i ctx₁.tests ctx₁.pole (F z.1,z.2):ℂ)
  let a₂ := fun z:E×E=>m₂ (G z.1)*(actualOuterPhysicalEndpointMask N ctx₂.basis ctx₂.origin ctx₂.cube
      ctx₂.profile ctx₂.q c i ctx₂.tests ctx₂.pole (G z.1,z.2):ℂ)
  let DD := fun z=>Dframe (shellCellFrame p z)
  let AA := fun z:E×E=>a₁ (z.1,w₀ (shellCellFrame p z))*star (a₂ (z.2,w₀ (shellCellFrame p z)))
  have ha₁ : Measurable a₁ := (hm₁.comp (F.measurable.comp measurable_fst)).mul
    (Complex.continuous_ofReal.measurable.comp ((actualOuterPhysicalEndpointMask_measurable N ctx₁.basis ctx₁.origin
      ctx₁.cube ctx₁.profile ctx₁.q c i ctx₁.tests ctx₁.pole).comp ((F.measurable.comp measurable_fst).prodMk measurable_snd)))
  have ha₂ : Measurable a₂ := (hm₂.comp (G.measurable.comp measurable_fst)).mul
    (Complex.continuous_ofReal.measurable.comp ((actualOuterPhysicalEndpointMask_measurable N ctx₂.basis ctx₂.origin
      ctx₂.cube ctx₂.profile ctx₂.q c i ctx₂.tests ctx₂.pole).comp ((G.measurable.comp measurable_fst).prodMk measurable_snd)))
  have hDD : Measurable DD := hDframe.comp (shellCellFrame_measurable p)
  have hAA : Measurable AA := shellCell_stationary_symbol_measurable p w₀ hw₀ a₁ a₂ ha₁ ha₂
  let target := fun z => shellPhysicalDistanceTarget n 1 r (DD z) (AA z)
  have htarget : Measurable target := by unfold target shellPhysicalDistanceTarget realPhaseExp; fun_prop
  change (∫ z, shellPhysicalDistanceTarget n 1 r (D z) _ ∂ctx₁.measure.prod ctx₂.measure)=
    ∫ z,target z ∂(ctx₁.measure.map F.symm).prod (ctx₂.measure.map G.symm)
  rw [Measure.map_prod_map ctx₁.measure ctx₂.measure F.symm.measurable G.symm.measurable,
    integral_map (F.symm.measurable.prodMap G.symm.measurable).aemeasurable htarget.aestronglyMeasurable]
  apply integral_congr_ae
  filter_upwards [hgeom] with z hz
  rcases z with ⟨x,y⟩
  dsimp only at hz
  unfold target DD AA a₁ a₂
  simp only [Prod.map_apply,F.apply_symm_apply,G.apply_symm_apply,hz.1,hz.2,star_mul,Complex.star_def,Complex.conj_ofReal]
  congr 1
  ring
end
end Falconer
