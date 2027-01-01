import Falconer.ActualWeightedClassFactor
import Falconer.ActualVariableRectangleRestriction
open Set MeasureTheory
open scoped ENNReal
namespace Falconer
noncomputable section
theorem actual_variable_deficit_initial_empty {X:Type*} [MeasurableSpace X]
    (m:Measure X) [IsFiniteMeasure m] (Γ G:ℕ→Set X) (N₀:ℕ)
    (C e:ℝ) (hC:0≤C) (he:0<e)
    (h:∀ N≥N₀,m (Γ N\G N)≤ENNReal.ofReal (C*((2:ℝ)^N)^(-e))) :
    ∃ C'≥(0:ℝ),∀ N,m (Γ N\(if N₀≤N then G N else ∅))≤ENNReal.ofReal (C'*((2:ℝ)^N)^(-e)) := by
  let C' := max C ((m univ).toReal*((2:ℝ)^N₀)^e)
  refine ⟨C',hC.trans (le_max_left _ _),?_⟩
  intro N
  by_cases hN:N₀≤N
  · rw [if_pos hN]
    exact (h N hN).trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)))
  · rw [if_neg hN,diff_empty]
    refine (measure_mono (subset_univ _)).trans ?_
    have hR : (2:ℝ)^N≤(2:ℝ)^N₀ := pow_le_pow_right₀ (by norm_num) (le_of_lt (lt_of_not_ge hN))
    have hp : ((2:ℝ)^N)^e≤((2:ℝ)^N₀)^e := Real.rpow_le_rpow (by positivity) hR he.le
    have hm : (m univ).toReal≥0 := ENNReal.toReal_nonneg
    calc
      m univ = ENNReal.ofReal (m univ).toReal := (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
      _ = ENNReal.ofReal ((m univ).toReal*((2:ℝ)^N)^e*((2:ℝ)^N)^(-e)) := by
        rw [mul_assoc,←Real.rpow_add (by positivity : 0<(2:ℝ)^N),add_neg_cancel,Real.rpow_zero,mul_one]
      _ ≤ _ := ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left hp hm).trans (le_max_right _ _)) (by positivity))
theorem actual_normalized_variable_deficit_restrict {E:Type*} [MeasurableSpace E]
    (μ ν:Measure E) [IsFiniteMeasure μ] [IsFiniteMeasure ν] (C D:Set E)
    (hCm:MeasurableSet C) (hDm:MeasurableSet D) (hC:0<μ C) (hD:0<ν D)
    (Γ G:ℕ→Set (E×E))
    (hΓ:∀ N,MeasurableSet (Γ N)) (hG:∀ N,MeasurableSet (G N))
    (K e:ℝ) (hK:0≤K) (hRate:∀ N,
      (μ.prod ν) (Γ N\G N)≤ENNReal.ofReal (K*((2:ℝ)^N)^(-e))) :
    let m' := ((μ C)⁻¹•μ.restrict C).prod ((ν D)⁻¹•ν.restrict D)
    let Γ' := fun N=>Γ N∩(C×ˢD)
    let G' := fun N=>G N∩(C×ˢD)
    ∃ K'≥(0:ℝ),∀ N,m' (Γ' N\G' N)≤ENNReal.ofReal (K'*((2:ℝ)^N)^(-e)) := by
  dsimp only
  let c := (μ C*ν D)⁻¹
  have hc : c≠⊤ := ENNReal.inv_ne_top.mpr (ENNReal.mul_pos_iff.mpr ⟨hC,hD⟩).ne'
  refine ⟨c.toReal*K,by positivity,?_⟩
  intro N
  rw [actual_normalized_product_restrict_eq μ ν C D hC hD,Measure.smul_apply,smul_eq_mul,
    Measure.restrict_apply (((hΓ N).inter (hCm.prod hDm)).diff ((hG N).inter (hCm.prod hDm)))]
  have h₂ : ((Γ N∩(C×ˢD))\(G N∩(C×ˢD)))∩(C×ˢD)⊆Γ N\G N := by
    intro p hp
    exact ⟨hp.1.1.1,fun h=>hp.1.2 ⟨h,hp.2⟩⟩
  refine (mul_le_mul_left' ((measure_mono h₂).trans (hRate N)) _).trans_eq ?_
  change c*ENNReal.ofReal (K*((2:ℝ)^N)^(-e))=_
  rw [←ENNReal.ofReal_toReal hc,←ENNReal.ofReal_mul ENNReal.toReal_nonneg,mul_assoc,
    ENNReal.toReal_ofReal ENNReal.toReal_nonneg]
end
end Falconer
