import Falconer.SmoothPatchParameterRectangleAC
open Set MeasureTheory Metric
open scoped ENNReal
namespace Falconer
noncomputable section
variable {E : Type*} [MetricSpace E] [MeasurableSpace E] [BorelSpace E]
  [SecondCountableTopology E]
/-- Absolute continuity and positive mass for a prepared positive relation
survive the exact original probability normalization on both endpoints. -/
theorem preparedRelation_original_of_normalized
    (μ ν : Measure E) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (A B : Set E) (hμ : 0<μ A) (hν : 0<ν B)
    (Γ : Set (E×E)) (hΓ : Γ⊆A×ˢB) (D : E×E→ℝ) (hD : Measurable D)
    (hpos : 0<(((μ A)⁻¹ • μ.restrict A).prod ((ν B)⁻¹ • ν.restrict B)) Γ)
    (hac : ((((μ A)⁻¹ • μ.restrict A).prod ((ν B)⁻¹ • ν.restrict B)).restrict Γ).map D≪volume) :
    0<(μ.prod ν) Γ ∧ ((μ.prod ν).restrict Γ).map D≪volume := by
  let μ' := (μ A)⁻¹ • μ.restrict A
  let ν' := (ν B)⁻¹ • ν.restrict B
  have hμac : μ'≪μ := Measure.smul_absolutelyContinuous.trans
    (Measure.absolutelyContinuous_of_le Measure.restrict_le_self)
  have hνac : ν'≪ν := Measure.smul_absolutelyContinuous.trans
    (Measure.absolutelyContinuous_of_le Measure.restrict_le_self)
  have hμr : μ.restrict A≪μ' := by
    have he : μ A • μ'=μ.restrict A := by
      dsimp [μ']; rw [smul_smul,ENNReal.mul_inv_cancel hμ.ne' (measure_ne_top _ _),one_smul]
    conv_lhs => rw [←he]
    exact Measure.smul_absolutelyContinuous
  have hνr : ν.restrict B≪ν' := by
    have he : ν B • ν'=ν.restrict B := by
      dsimp [ν']; rw [smul_smul,ENNReal.mul_inv_cancel hν.ne' (measure_ne_top _ _),one_smul]
    conv_lhs => rw [←he]
    exact Measure.smul_absolutelyContinuous
  have hrestrict := (hμr.prod hνr).restrict Γ
  rw [Measure.prod_restrict,Measure.restrict_restrict_of_subset hΓ] at hrestrict
  refine ⟨?_,(hrestrict.map hD).trans hac⟩
  by_contra! hn
  exact (not_lt_of_ge (le_of_eq ((hμac.prod hνac) (le_antisymm hn (zero_le _))))) hpos
end
end Falconer
