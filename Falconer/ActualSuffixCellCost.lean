import Falconer.ActualSuffixCellLaw

open Set MeasureTheory
open scoped ENNReal
namespace Falconer
noncomputable section
open TranslatedBinCollision

/-- A fixed true local projected collision bound transfers to the original
distance law, with the original product mass squared and no atomic error. -/
theorem suffix_cell_law_cost
    {E : Type*} [MeasurableSpace E]
    (μ ν : Measure E) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (X Y : Set E) (hX : MeasurableSet X) (hY : MeasurableSet Y)
    (D : E×E → ℝ) (hD : Measurable D) (e c : ℝ)
    (K : ℕ) (L : ℝ) (hL : 0≤L)
    (proj : Y → ℝ)
    (hproj : Measurable proj)
    (hcollision :
      (((μ.comap ((↑):X→E)).prod (μ.comap ((↑):X→E))).prod
      ((ν.comap ((↑):Y→E)).prod (ν.comap ((↑):Y→E))))
      {q : (X×X)×(Y×Y) | |D (q.1.1,q.2.1)-D (q.1.2,q.2.2)|≤c*e} ≤
        (K:ℝ≥0∞)*((μ.comap ((↑):X→E)) univ)^2 *
          ((ν.comap ((↑):Y→E)).prod (ν.comap ((↑):Y→E)))
            (Prod.map proj proj ⁻¹' collision e 1 0))
    (hcount :
      (((ν.comap ((↑):Y→E)).prod (ν.comap ((↑):Y→E)))
            (Prod.map proj proj ⁻¹' collision e 1 0)).toReal ≤
      L*(((ν.comap ((↑):Y→E)) univ).toReal)^2) :
    let law := ((μ.restrict X).prod (ν.restrict Y)).map D
    ((law.prod law) (collision e c 0)).toReal ≤ (K:ℝ)*L*(law univ).toReal^2 := by
  dsimp only
  let μ' := μ.comap ((↑):X→E)
  let ν' := ν.comap ((↑):Y→E)
  let law := ((μ.restrict X).prod (ν.restrict Y)).map D
  have hp : (ν'.prod ν') (Prod.map proj proj ⁻¹' collision e 1 0) ≠ ⊤ := measure_ne_top _ _
  have hμ : μ' univ ≠ ⊤ := measure_ne_top _ _
  have hh : (K:ℝ≥0∞)*(μ' univ)^2*((ν'.prod ν') (Prod.map proj proj ⁻¹' collision e 1 0)) ≠ ⊤ := by
    exact ENNReal.mul_ne_top (ENNReal.mul_ne_top (by simp) (ENNReal.pow_ne_top hμ)) hp
  have H := ENNReal.toReal_mono hh hcollision
  rw [ENNReal.toReal_mul,ENNReal.toReal_mul,ENNReal.toReal_pow,ENNReal.toReal_natCast] at H
  have hmass : law univ = μ' univ*ν' univ := by
    dsimp [law]
    have hD' : Measurable (fun q : X×Y => D (q.1,q.2)) :=
      hD.comp (measurable_subtype_coe.prodMap measurable_subtype_coe)
    rw [suffix_cell_law_eq μ ν X Y hX hY D hD,Measure.map_apply hD' MeasurableSet.univ,
      Set.preimage_univ, ← Set.univ_prod_univ, Measure.prod_prod]
  change ((law.prod law) (collision e c 0)).toReal ≤ _
  rw [suffix_cell_law_collision_eq μ ν X Y hX hY D hD]
  refine H.trans ?_
  rw [hmass,ENNReal.toReal_mul,mul_pow]
  calc
    _ ≤ (K:ℝ)*(μ' univ).toReal^2*(L*(ν' univ).toReal^2) :=
      mul_le_mul_of_nonneg_left hcount (by positivity)
    _ = _ := by ring
end
end Falconer
