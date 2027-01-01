import Falconer.SmoothPatchTransverseOriginalAC
import Falconer.SmoothPatchCountableCover
open Set MeasureTheory Metric Filter
open scoped ENNReal
namespace Falconer
noncomputable section
/-- Passing from normalized positive local marginals to original
restrictions by exact scalar cancellation preserves AC. Zero mass
rectangles require no analytic estimate. -/
theorem smoothPatch_original_rectangle_AC_of_normalized
    {E : Type*} [MetricSpace E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    (μ ν : Measure E) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (A B : Set E) (hA : MeasurableSet A) (hB : MeasurableSet B)
    (D : E×E→ℝ) (hD : Measurable D)
    (hNorm : 0<μ A → 0<ν B →
      (((μ A)⁻¹ • μ.restrict A).prod ((ν B)⁻¹ • ν.restrict B)).map D≪volume) :
    ((μ.restrict A).prod (ν.restrict B)).map D≪volume := by
  by_cases hμ : 0<μ A
  · by_cases hν : 0<ν B
    · have hμ' : μ.restrict A≪(μ A)⁻¹ • μ.restrict A := by
        have he : μ A • ((μ A)⁻¹ • μ.restrict A)=μ.restrict A := by
          rw [smul_smul,ENNReal.mul_inv_cancel hμ.ne' (measure_ne_top _ _),one_smul]
        conv_lhs => rw [←he]
        exact Measure.smul_absolutelyContinuous
      have hν' : ν.restrict B≪(ν B)⁻¹ • ν.restrict B := by
        have he : ν B • ((ν B)⁻¹ • ν.restrict B)=ν.restrict B := by
          rw [smul_smul,ENNReal.mul_inv_cancel hν.ne' (measure_ne_top _ _),one_smul]
        conv_lhs => rw [←he]
        exact Measure.smul_absolutelyContinuous
      exact ((hμ'.prod hν').map hD).trans (hNorm hμ hν)
    · have he : ν.restrict B=0 := by
        rw [Measure.restrict_eq_zero]
        exact nonpos_iff_eq_zero.mp (le_of_not_gt hν)
      rw [he,Measure.prod_zero,Measure.map_zero]
      exact Measure.AbsolutelyContinuous.zero _
  · have he : μ.restrict A=0 := by
      rw [Measure.restrict_eq_zero]
      exact nonpos_iff_eq_zero.mp (le_of_not_gt hμ)
    rw [he,Measure.zero_prod,Measure.map_zero]
    exact Measure.AbsolutelyContinuous.zero _

/-- Countably glue actual ambient-parameter rectangles on a transverse
chart locus. The original marginal remains a measure on the ambient
space and the second rectangle is the literal image of a parameter
ball. No measure on the parameter is assumed and the locus itself
need not be measurable. -/
theorem smoothPatch_parameter_rectangles_AC
    {E V : Type*} [MetricSpace E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    [MetricSpace V] [SecondCountableTopology V]
    (μ ν : Measure E) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (D : E×E→ℝ) (hD : Measurable D) (ψ : V→E) (S : Set (E×V))
    (hlocal : ∀ p∈S, ∃ r>0, MeasurableSet (ψ '' closedBall p.2 r) ∧
      ((μ.restrict (closedBall p.1 r)).prod (ν.restrict (ψ '' closedBall p.2 r))).map D≪volume) :
    ((μ.prod ν).restrict ((fun p:E×V=>(p.1,ψ p.2)) '' S)).map D≪volume := by
  obtain ⟨I,hIc,hI,hcover⟩ := smoothPatch_countable_rectangles S
    (fun A B => MeasurableSet (ψ '' B) ∧ ((μ.restrict A).prod (ν.restrict (ψ '' B))).map D≪volume) hlocal
  letI : Countable I := hIc.to_subtype
  refine Measure.AbsolutelyContinuous.mk ?_
  intro t ht hzero
  rw [Measure.map_apply hD ht,Measure.restrict_apply (hD ht)]
  have hn (i : I) : (μ.prod ν) ((D ⁻¹' t) ∩
      (closedBall i.1.1.1 i.1.2 ×ˢ (ψ '' closedBall i.1.1.2 i.1.2)))=0 := by
    have h := (hI i.1 i.2).2.2 hzero
    rw [Measure.prod_restrict,Measure.map_apply hD ht,Measure.restrict_apply (hD ht)] at h
    exact h
  refine measure_mono_null ?_ (measure_iUnion_null hn)
  rintro p ⟨hp,⟨q,hq,rfl⟩⟩
  obtain ⟨i,hi⟩ := mem_iUnion.mp (hcover hq)
  obtain ⟨hiI,hip⟩ := mem_iUnion.mp hi
  exact mem_iUnion.mpr ⟨⟨i,hiI⟩,hp,ball_subset_closedBall hip.1,
      ⟨q.2,ball_subset_closedBall hip.2,rfl⟩⟩
end
end Falconer
