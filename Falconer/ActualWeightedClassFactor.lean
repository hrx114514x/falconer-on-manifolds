import Falconer.ActualChargedProductClasses
import Falconer.IntrinsicChargedLocalShellShifted
open Set MeasureTheory Filter Metric
open scoped ENNReal
namespace Falconer
noncomputable section
theorem actual_weighted_class_factor {E : Type*} [MeasurableSpace E]
    (μ ν : Measure E) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (A B P Z : Set E) (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hP : MeasurableSet P) (hZ : MeasurableSet Z) (hAP : A⊆P) (hBZ : B⊆Z)
    (X Y : Set E) (hAX : A⊆X) (hBY : B⊆Y)
    (f : E×E→ℝ≥0∞) :
    (((μ.prod ν).restrict (X×ˢY)).withDensity f).restrict (A×ˢB)=
      (μ A*ν B) • (((((μ A)⁻¹•μ.restrict A).prod ((ν B)⁻¹•ν.restrict B)).restrict (P×ˢZ)).withDensity f) := by
  let μ' := chargedOriginalClassLaw μ A
  let ν' := chargedOriginalClassLaw ν B
  haveI : IsFiniteMeasure μ' := chargedOriginalClassLaw_finite μ A
  haveI : IsFiniteMeasure ν' := chargedOriginalClassLaw_finite ν B
  have hμ : μ'.restrict P=μ' := by
    dsimp [μ',chargedOriginalClassLaw]
    rw [Measure.restrict_smul,Measure.restrict_restrict hP,inter_eq_right.mpr hAP]
  have hν : ν'.restrict Z=ν' := by
    dsimp [ν',chargedOriginalClassLaw]
    rw [Measure.restrict_smul,Measure.restrict_restrict hZ,inter_eq_right.mpr hBZ]
  have he : (A×ˢB)∩(X×ˢY)=A×ˢB := inter_eq_left.mpr (Set.prod_mono hAX hBY)
  rw [restrict_withDensity (hA.prod hB),Measure.restrict_restrict (hA.prod hB),he,
    charged_product_class_factorization μ ν A B,ENNReal.ofReal_toReal (measure_ne_top _ _),
    Measure.prod_prod,withDensity_smul_measure]
  have hnorm : (μ'.prod ν').restrict (P×ˢZ)=μ'.prod ν' := by
    rw [←Measure.prod_restrict,hμ,hν]
  rw [show (((μ A)⁻¹•μ.restrict A).prod ((ν B)⁻¹•ν.restrict B)).restrict (P×ˢZ)=
    (μ'.prod ν') from hnorm]

theorem actual_shell_tail_initial_empty {X : Type*} [MeasurableSpace X]
    (m:Measure X) [IsFiniteMeasure m] (G:ℕ→Set X) (N₀:ℕ)
    (C e:ℝ) (hC:0≤C) (he:0<e)
    (h : ∀ N≥N₀,m (G N)ᶜ≤ENNReal.ofReal (C*((2:ℝ)^N)^(-e))) :
    ∃ C'≥(0:ℝ),∀ N,m (if N₀≤N then G N else ∅)ᶜ≤ENNReal.ofReal (C'*((2:ℝ)^N)^(-e)) := by
  let C' := max C ((m univ).toReal*((2:ℝ)^N₀)^e)
  refine ⟨C',hC.trans (le_max_left _ _),?_⟩
  intro N
  by_cases hN:N₀≤N
  · rw [if_pos hN]
    exact (h N hN).trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)))
  · rw [if_neg hN,compl_empty]
    have hR : (2:ℝ)^N≤(2:ℝ)^N₀ := pow_le_pow_right₀ (by norm_num) (le_of_lt (lt_of_not_ge hN))
    have hp : ((2:ℝ)^N)^e≤((2:ℝ)^N₀)^e := Real.rpow_le_rpow (by positivity) hR he.le
    have hm : (m univ).toReal≥0 := ENNReal.toReal_nonneg
    calc
      m univ = ENNReal.ofReal (m univ).toReal := (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
      _ = ENNReal.ofReal ((m univ).toReal*((2:ℝ)^N)^e*((2:ℝ)^N)^(-e)) := by
        rw [mul_assoc,←Real.rpow_add (by positivity : 0<(2:ℝ)^N),add_neg_cancel,Real.rpow_zero,mul_one]
      _ ≤ _ := ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left hp hm).trans (le_max_right _ _)) (by positivity))
end
end Falconer
