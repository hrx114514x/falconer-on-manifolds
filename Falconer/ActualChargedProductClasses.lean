import Falconer.ActualChargedTransfer
open Set MeasureTheory
open scoped ENNReal BigOperators
namespace Falconer
noncomputable section

/-- The literal normalized original endpoint class law, not a selected
subset of a good fibre or a new measure on the original cell. -/
def chargedOriginalClassLaw {X : Type*} [MeasurableSpace X] (μ : Measure X) (C : Set X) :
    Measure X := (μ C)⁻¹ • μ.restrict C

theorem chargedOriginalClassLaw_finite {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] (C : Set X) :
    IsFiniteMeasure (chargedOriginalClassLaw μ C) := by
  constructor
  rw [chargedOriginalClassLaw,Measure.smul_apply,smul_eq_mul,Measure.restrict_apply_univ]
  by_cases h : μ C=0
  · simp [h]
  · rw [ENNReal.inv_mul_cancel h (measure_ne_top _ _)]
    norm_num

theorem chargedOriginalClassLaw_mass {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] (C : Set X) (h : 0<μ C) :
    (chargedOriginalClassLaw μ C) univ=1 := by
  rw [chargedOriginalClassLaw,Measure.smul_apply,smul_eq_mul,Measure.restrict_apply_univ,
    ENNReal.inv_mul_cancel h.ne' (measure_ne_top _ _)]

theorem chargedOriginalClassLaw_restrict {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] (C : Set X) :
    μ.restrict C=ENNReal.ofReal ((μ C).toReal) • chargedOriginalClassLaw μ C := by
  rw [ENNReal.ofReal_toReal (measure_ne_top _ _),chargedOriginalClassLaw,smul_smul]
  by_cases h : μ C=0
  · rw [h,zero_mul,zero_smul,Measure.restrict_eq_zero.mpr h]
  · rw [ENNReal.mul_inv_cancel h (measure_ne_top _ _),one_smul]

/-- Product of actual original conditional class restrictions is
exactly the normalized original product on that class pair. -/
theorem charged_product_class_factorization {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (C : Set X) (D : Set Y) :
    (μ.prod ν).restrict (C×ˢD) =
      ENNReal.ofReal (((μ.prod ν) (C×ˢD)).toReal) •
        ((chargedOriginalClassLaw μ C).prod (chargedOriginalClassLaw ν D)) := by
  let m := chargedOriginalClassLaw μ C
  let n := chargedOriginalClassLaw ν D
  haveI : IsFiniteMeasure m := chargedOriginalClassLaw_finite μ C
  haveI : IsFiniteMeasure n := chargedOriginalClassLaw_finite ν D
  have hμ := chargedOriginalClassLaw_restrict μ C
  have hν := chargedOriginalClassLaw_restrict ν D
  rw [←Measure.prod_restrict,Measure.prod_prod,ENNReal.toReal_mul,ENNReal.ofReal_mul ENNReal.toReal_nonneg]
  change (μ.restrict C).prod (ν.restrict D)=
    (ENNReal.ofReal (μ C).toReal*ENNReal.ofReal (ν D).toReal) • m.prod n
  rw [hμ,hν]
  ext s hs
  rw [Measure.prod_apply hs,Measure.smul_apply,smul_eq_mul,Measure.prod_apply hs]
  simp_rw [Measure.smul_apply,smul_eq_mul]
  rw [lintegral_smul_measure,smul_eq_mul,lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,mul_assoc]

/-- All original class pairs form a measurable disjoint index family
whenever endpoint classes are individually disjoint. -/
theorem charged_product_class_disjoint {X Y I J : Type*}
    (I₀ : Finset I) (J₀ : Finset J) (C : I→Set X) (D : J→Set Y)
    (hC : ∀ i∈I₀,∀ j∈I₀,i≠j→Disjoint (C i) (C j))
    (hD : ∀ i∈J₀,∀ j∈J₀,i≠j→Disjoint (D i) (D j)) :
    ∀ p∈I₀.product J₀,∀ q∈I₀.product J₀,p≠q→
      Disjoint (C p.1×ˢD p.2) (C q.1×ˢD q.2) := by
  intro p hp q hq hne
  have hp' := Finset.mem_product.mp hp
  have hq' := Finset.mem_product.mp hq
  apply Set.disjoint_left.mpr
  intro xy hxy hxy'
  by_cases h : p.1=q.1
  · have hh : p.2≠q.2 := fun h2=>hne (Prod.ext h h2)
    exact Set.disjoint_left.mp (hD p.2 hp'.2 q.2 hq'.2 hh) hxy.2 hxy'.2
  · exact Set.disjoint_left.mp (hC p.1 hp'.1 q.1 hq'.1 h) hxy.1 hxy'.1

end
end Falconer
