import Falconer.ActualPositivePreparedShell
import Falconer.ActualLocalProbabilityRelation
open Set MeasureTheory
open scoped ENNReal
namespace Falconer
noncomputable section
/-- Literal normalized local restrictions used by the analytical
preparation. It is not an AC hypothesis on the original components:
the only analytic assumption is the actual prepared masked shell on
a normalized original rectangle. -/
def NormalizedLocalPreparedShell {E : Type*} [MeasurableSpace E]
    (μ ν : Measure E) (D : E×E→ℝ) (rel : Set (E×E)) : Prop :=
  ∃ A B : Set E,MeasurableSet A ∧ MeasurableSet B ∧ 0<μ A ∧ 0<ν B ∧
    ActualPositivePreparedShell (((μ A)⁻¹ • μ.restrict A).prod ((ν B)⁻¹ • ν.restrict B)) D rel

theorem normalized_local_prepared_positive_original
    {E : Type*} [MetricSpace E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    (μ ν : Measure E) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (D : E×E→ℝ) (hD : Measurable D) (rel : Set (E×E)) (hrel : MeasurableSet rel)
    (h : NormalizedLocalPreparedShell μ ν D rel) :
    ∃ Γ⊆rel,MeasurableSet Γ ∧ 0<(μ.prod ν) Γ ∧ ((μ.prod ν).restrict Γ).map D≪volume := by
  obtain ⟨A,B,hA,hB,hμ,hν,hPrep⟩ := h
  let μ' := (μ A)⁻¹ • μ.restrict A
  let ν' := (ν B)⁻¹ • ν.restrict B
  haveI : IsFiniteMeasure μ' := by
    constructor
    dsimp [μ']
    rw [Measure.restrict_apply MeasurableSet.univ,univ_inter,ENNReal.inv_mul_cancel hμ.ne' (measure_ne_top _ _)]
    exact ENNReal.one_lt_top
  haveI : IsFiniteMeasure ν' := by
    constructor
    dsimp [ν']
    rw [Measure.restrict_apply MeasurableSet.univ,univ_inter,ENNReal.inv_mul_cancel hν.ne' (measure_ne_top _ _)]
    exact ENNReal.one_lt_top
  obtain ⟨Γ,hΓ,hΓpos,hΓac⟩ := actual_positive_prepared_shell_AC (μ'.prod ν') D hD rel hPrep
  have hμ' : μ' Aᶜ=0 := by
    dsimp [μ']
    rw [Measure.restrict_apply hA.compl,compl_inter_self,measure_empty,mul_zero]
  have hν' : ν' Bᶜ=0 := by
    dsimp [ν']
    rw [Measure.restrict_apply hB.compl,compl_inter_self,measure_empty,mul_zero]
  have hfull := Measure.measure_prod_compl_eq_zero hμ' hν'
  let Γ' := (rel∩Γ)∩(A×ˢB)
  have hΓ'p : 0<(μ'.prod ν') Γ' := by
    have hdiff : (μ'.prod ν') ((rel∩Γ)\(A×ˢB))=0 := measure_mono_null (fun p hp=>hp.2) hfull
    have H := measure_le_inter_add_diff (μ'.prod ν') (rel∩Γ) (A×ˢB)
    rw [hdiff,add_zero] at H
    exact hΓpos.trans_le H
  have hsub : Γ'⊆Γ := fun p hp=>hp.1.2
  have hΓ'ac : ((μ'.prod ν').restrict Γ').map D≪volume :=
    (Measure.absolutelyContinuous_of_le (Measure.map_mono (Measure.restrict_mono_set _ hsub) hD)).trans hΓac
  obtain ⟨hΓ'mass,hΓ'a⟩ := preparedRelation_original_of_normalized μ ν A B hμ hν Γ' inter_subset_right D hD hΓ'p hΓ'ac
  exact ⟨Γ',fun p hp=>hp.1.1,(hrel.inter hΓ).inter (hA.prod hB),hΓ'mass,hΓ'a⟩
end
end Falconer
