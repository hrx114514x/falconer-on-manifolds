import Falconer.MeasureEndpoint
import Falconer.ActualLocalProbabilityRelation
open Set MeasureTheory Filter
open scoped ENNReal
namespace Falconer
noncomputable section
/-- Positive AC from a literal component pair restriction gives a
positive AC subrelation of the original requested R. Both components
are actual restrictions, so no conclusion is made for unrelated
larger ambient measure. -/
theorem positive_original_relation_of_component
    {E : Type*} [MeasurableSpace E]
    (μ ν : Measure E) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (A B : Set E) (hA : MeasurableSet A) (hB : MeasurableSet B)
    (R Γ : Set (E×E)) (hR : MeasurableSet R) (hΓ : MeasurableSet Γ)
    (D : E×E→ℝ) (hD : Measurable D)
    (hpos : 0<((μ.restrict A).prod (ν.restrict B)) (R∩Γ))
    (hac : ((((μ.restrict A).prod (ν.restrict B)).restrict Γ).map D)≪volume) :
    ∃ Γ'⊆R,MeasurableSet Γ' ∧ 0<(μ.prod ν) Γ' ∧ ((μ.prod ν).restrict Γ').map D≪volume := by
  let Γ' := (R∩Γ)∩(A×ˢB)
  refine ⟨Γ',fun p hp=>hp.1.1,(hR.inter hΓ).inter (hA.prod hB),?_,?_⟩
  · rw [Measure.prod_restrict,Measure.restrict_apply (hR.inter hΓ)] at hpos
    exact hpos
  · have he : (μ.prod ν).restrict Γ'=
        (((μ.restrict A).prod (ν.restrict B)).restrict Γ).restrict R := by
      rw [Measure.prod_restrict,Measure.restrict_restrict hΓ,Measure.restrict_restrict hR]
      congr 1
      ext p; constructor
      · rintro ⟨⟨hpR,hpΓ⟩,hpAB⟩
        exact ⟨hpR,hpΓ,hpAB⟩
      · rintro ⟨hpR,hpΓ,hpAB⟩
        exact ⟨⟨hpR,hpΓ⟩,hpAB⟩
    rw [he]
    exact restrict_map_absolutelyContinuous hD R hac

/-- Symmetric distance and symmetric local relation transfer the
exact original restricted AC across endpoint swap. -/
theorem original_restricted_AC_swap
    {E : Type*} [MeasurableSpace E]
    (μ ν : Measure E) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (C : Set (E×E)) (D : E×E→ℝ) (hD : Measurable D)
    (hC : ∀ p,p.swap∈C↔p∈C)
    (hSym : ∀ p∈C,D p=D p.swap)
    (hac : ((ν.prod μ).restrict C).map D≪volume) :
    ((μ.prod ν).restrict C).map D≪volume := by
  refine Measure.AbsolutelyContinuous.mk ?_
  intro t ht ht0
  have H := hac ht0
  rw [Measure.map_apply hD ht,Measure.restrict_apply (hD ht)] at H ⊢
  rw [←Measure.prod_swap (μ:=ν) (ν:=μ)]
  have he : (Prod.swap ⁻¹' (D ⁻¹' t ∩ C))=D ⁻¹' t ∩ C := by
    ext p
    constructor
    · rintro ⟨hp,hpC⟩
      refine ⟨?_,(hC p).mp hpC⟩
      change D p.swap∈t at hp
      change D p∈t
      rwa [hSym p ((hC p).mp hpC)]
    · rintro ⟨hp,hpC⟩
      refine ⟨?_,(hC p).mpr hpC⟩
      change D p.swap∈t
      rwa [←hSym p hpC]
  have he' : (Measure.map Prod.swap (ν.prod μ)) (D ⁻¹' t∩C) =
      (ν.prod μ) (Prod.swap ⁻¹' (D ⁻¹' t∩C)) :=
    ((MeasurableEquiv.prodComm : (E×E)≃ᵐ(E×E)).measurableEmbedding.map_apply _ _)
  rw [he',he,H]
end
end Falconer
