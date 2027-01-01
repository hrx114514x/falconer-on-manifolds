import Falconer.ActualChargedProductClasses
import Falconer.ActualPositivePreparedVariableWeightedMask
import Falconer.ActualNormalizedCapTransfer
open Set MeasureTheory Metric Filter
open scoped ENNReal symmDiff
namespace Falconer
noncomputable section
theorem actual_rectangles_restrict_product {E I:Type*} [MeasurableSpace E]
    (s:Finset I) (X Y:I→Set E) (C D:Set E)
    (hX:∀ i∈s,MeasurableSet (X i)) (hY:∀ i∈s,MeasurableSet (Y i))
    (hC:MeasurableSet C) (hD:MeasurableSet D)
    (hdis:∀ i∈s,∀ j∈s,i≠j→Disjoint (X i×ˢY i) (X j×ˢY j)) :
    ((⋃ i∈s,X i×ˢY i)∩(C×ˢD))=⋃ i∈s,(X i∩C)×ˢ(Y i∩D) ∧
    (∀ i∈s,MeasurableSet (X i∩C) ∧ MeasurableSet (Y i∩D)) ∧
    (∀ i∈s,∀ j∈s,i≠j→Disjoint ((X i∩C)×ˢ(Y i∩D)) ((X j∩C)×ˢ(Y j∩D))) := by
  refine ⟨?_,fun i hi=>⟨(hX i hi).inter hC,(hY i hi).inter hD⟩,?_⟩
  · ext p
    constructor
    · rintro ⟨hp,hCD⟩
      obtain ⟨i,hi,hp⟩ := mem_iUnion₂.mp hp
      exact mem_iUnion₂.mpr ⟨i,hi,⟨⟨hp.1,hCD.1⟩,⟨hp.2,hCD.2⟩⟩⟩
    · intro hp
      obtain ⟨i,hi,hp⟩ := mem_iUnion₂.mp hp
      exact ⟨mem_iUnion₂.mpr ⟨i,hi,⟨hp.1.1,hp.2.1⟩⟩,⟨hp.1.2,hp.2.2⟩⟩
  · intro i hi j hj hij
    exact (hdis i hi j hj hij).mono (Set.prod_mono inter_subset_left inter_subset_left)
      (Set.prod_mono inter_subset_left inter_subset_left)

theorem actual_normalized_product_restrict_eq {E:Type*} [MeasurableSpace E]
    (μ ν:Measure E) [IsFiniteMeasure μ] [IsFiniteMeasure ν] (C D:Set E)
    (hC:0<μ C) (hD:0<ν D) :
    ((μ C)⁻¹•μ.restrict C).prod ((ν D)⁻¹•ν.restrict D)=
      (μ C*ν D)⁻¹•(μ.prod ν).restrict (C×ˢD) := by
  have h := charged_product_class_factorization μ ν C D
  rw [Measure.prod_prod,ENNReal.ofReal_toReal (ENNReal.mul_lt_top (measure_lt_top _ _) (measure_lt_top _ _)).ne] at h
  rw [h,smul_smul,ENNReal.inv_mul_cancel (ENNReal.mul_pos_iff.mpr ⟨hC,hD⟩).ne'
    (ENNReal.mul_lt_top (measure_lt_top _ _) (measure_lt_top _ _)).ne,one_smul]
  rfl

theorem actual_normalized_variable_tail_restrict {E:Type*} [MeasurableSpace E]
    (μ ν:Measure E) [IsFiniteMeasure μ] [IsFiniteMeasure ν] (C D:Set E)
    (hCm:MeasurableSet C) (hDm:MeasurableSet D) (hC:0<μ C) (hD:0<ν D)
    (Γ:Set (E×E)) (ΓN G:ℕ→Set (E×E))
    (hΓ:MeasurableSet Γ) (hΓN:∀ N,MeasurableSet (ΓN N)) (hG:∀ N,MeasurableSet (G N))
    (e K:ℝ) (hK:0≤K) (hRate:∀ N,
      (μ.prod ν) (Γ∆ΓN N)+(μ.prod ν) (ΓN N\G N)≤ENNReal.ofReal (K*((2:ℝ)^N)^(-e))) :
    let m' := ((μ C)⁻¹•μ.restrict C).prod ((ν D)⁻¹•ν.restrict D)
    let Γ' := Γ∩(C×ˢD)
    let ΓN' := fun N=>ΓN N∩(C×ˢD)
    let G' := fun N=>G N∩(C×ˢD)
    ∃ K'≥(0:ℝ),∀ N,m' (Γ'∆ΓN' N)+m' (ΓN' N\G' N)≤ENNReal.ofReal (K'*((2:ℝ)^N)^(-e)) := by
  dsimp only
  let c := (μ C*ν D)⁻¹
  have hc : c≠⊤ := ENNReal.inv_ne_top.mpr (ENNReal.mul_pos_iff.mpr ⟨hC,hD⟩).ne'
  refine ⟨c.toReal*K,by positivity,?_⟩
  intro N
  rw [actual_normalized_product_restrict_eq μ ν C D hC hD]
  simp only [Measure.smul_apply,smul_eq_mul]
  rw [Measure.restrict_apply ((hΓ.inter (hCm.prod hDm)).symmDiff ((hΓN N).inter (hCm.prod hDm))),
    Measure.restrict_apply (((hΓN N).inter (hCm.prod hDm)).diff ((hG N).inter (hCm.prod hDm))),←mul_add]
  have h₁ : ((Γ∩(C×ˢD))∆(ΓN N∩(C×ˢD)))∩(C×ˢD)⊆Γ∆ΓN N := by
    intro p hp
    rcases hp.1 with hp'|hp'
    · exact Or.inl ⟨hp'.1.1,fun h=>hp'.2 ⟨h,hp.2⟩⟩
    · exact Or.inr ⟨hp'.1.1,fun h=>hp'.2 ⟨h,hp.2⟩⟩
  have h₂ : ((ΓN N∩(C×ˢD))\(G N∩(C×ˢD)))∩(C×ˢD)⊆ΓN N\G N := by
    intro p hp
    exact ⟨hp.1.1.1,fun h=>hp.1.2 ⟨h,hp.2⟩⟩
  refine (mul_le_mul_left' ((add_le_add (measure_mono h₁) (measure_mono h₂)).trans (hRate N)) _).trans_eq ?_
  change c*ENNReal.ofReal (K*((2:ℝ)^N)^(-e))=_
  rw [←ENNReal.ofReal_toReal hc,←ENNReal.ofReal_mul ENNReal.toReal_nonneg,mul_assoc,
    ENNReal.toReal_ofReal ENNReal.toReal_nonneg]
end
end Falconer
