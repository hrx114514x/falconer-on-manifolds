import Falconer.ActualPreparedMaskShellGlue
import Falconer.SmoothPatchRankLocusLaw
open Set Metric MeasureTheory Filter
open scoped ENNReal
namespace Falconer
noncomputable section
theorem smoothPatch_preparedMaskShell_zero {E : Type*} [MeasurableSpace E]
    (D : E×E→ℝ) (G : ℕ→Set (E×E)) : SmoothPatchPreparedMaskShell 0 D G := by
  refine ⟨fun _=>∅,fun _=>⟨MeasurableSet.empty,empty_subset _⟩,fun _ _=>0,
    fun _=>measurable_const,fun _ _=>zero_le _,fun _ p hp=>False.elim hp,
    0,1,0,1,le_rfl,zero_lt_one,le_rfl,zero_lt_one,?_,?_⟩
  · simp
  · intro n
    simp [spatialMeasureFourier]
theorem smoothPatch_preparedMaskShell_mono {E : Type*} [MeasurableSpace E]
    (m : Measure (E×E)) (D : E×E→ℝ) (G G' : ℕ→Set (E×E))
    (h : ∀ N,G N⊆G' N) (H : SmoothPatchPreparedMaskShell m D G) :
    SmoothPatchPreparedMaskShell m D G' := by
  obtain ⟨K,hK,rest⟩ := H
  exact ⟨K,fun N=>⟨(hK N).1,(hK N).2.trans (h N)⟩,rest⟩
theorem smoothPatch_preparedMaskShell_smul {E : Type*} [MeasurableSpace E]
    (m : Measure (E×E)) [IsFiniteMeasure m] (D : E×E→ℝ) (G : ℕ→Set (E×E))
    (c : ℝ≥0∞) (hc : c≠⊤) (H : SmoothPatchPreparedMaskShell m D G) :
    SmoothPatchPreparedMaskShell (c•m) D G := by
  obtain ⟨K,hK,b,hb,hbl,hbK,A,e,B,γ,hA,he,hB,hγ,hR,hS⟩ := H
  refine ⟨K,hK,b,hb,hbl,hbK,c.toReal*A,e,c.toReal^2*B,γ,by positivity,he,by positivity,hγ,?_,?_⟩
  · intro N
    rw [Measure.smul_apply,smul_eq_mul]
    refine (mul_le_mul_left' (hR N) _).trans_eq ?_
    rw [←ENNReal.ofReal_toReal hc,←ENNReal.ofReal_mul ENNReal.toReal_nonneg,mul_assoc,ENNReal.toReal_ofReal ENNReal.toReal_nonneg]
  · intro n
    let N := n+1
    let R := (2:ℝ)^N
    change (∫⁻ r in Icc (R/2) (2*R),ENNReal.ofReal (‖spatialMeasureFourier (((c•m).withDensity (b N)).map D) r‖^2))≤_
    rw [withDensity_smul_measure,Measure.map_smul]
    letI : IsFiniteMeasure (m.withDensity (b N)) :=
      charged_bounded_density_finite _ _ 1 (by simp) (hbl N)
    let τ := (m.withDensity (b N)).map D
    letI : IsFiniteMeasure τ := Measure.isFiniteMeasure_map _ _
    simp_rw [ENNReal.ofReal_pow (norm_nonneg _),ofReal_norm_eq_enorm]
    rw [smoothPatch_fourier_shell_smul τ c hc _]
    have hSN := hS n
    simp_rw [ENNReal.ofReal_pow (norm_nonneg _),ofReal_norm_eq_enorm] at hSN
    refine (mul_le_mul_left' hSN _).trans_eq ?_
    rw [←ENNReal.ofReal_toReal hc,←ENNReal.ofReal_pow ENNReal.toReal_nonneg,
      ←ENNReal.ofReal_mul (sq_nonneg _),mul_assoc,ENNReal.toReal_ofReal ENNReal.toReal_nonneg]
theorem smoothPatch_preparedMaskShell_finset_restrict {E I : Type*} [MeasurableSpace E]
    (m : Measure (E×E)) [IsFiniteMeasure m] (D : E×E→ℝ) (hD : Measurable D)
    (G : ℕ→Set (E×E)) (s : Finset I) (C : I→Set (E×E))
    (hC : ∀ i∈s,MeasurableSet (C i))
    (hd : ∀ i∈s,∀ j∈s,i≠j→Disjoint (C i) (C j))
    (H : ∀ i∈s,SmoothPatchPreparedMaskShell (m.restrict (C i)) D G) :
    SmoothPatchPreparedMaskShell (m.restrict (⋃ i∈s,C i)) D G := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using smoothPatch_preparedMaskShell_zero D G
  | @insert i t hi ih =>
    have htC : ∀ j∈t,MeasurableSet (C j) := fun j hj=>hC j (Finset.mem_insert_of_mem hj)
    have hd' : ∀ j∈t,∀ k∈t,j≠k→Disjoint (C j) (C k) := fun j hj k hk hne=>
      hd j (Finset.mem_insert_of_mem hj) k (Finset.mem_insert_of_mem hk) hne
    have hT : MeasurableSet (⋃ j∈t,C j) := t.measurableSet_biUnion htC
    have hdT : Disjoint (C i) (⋃ j∈t,C j) := by
      apply Set.disjoint_left.mpr
      intro x hxi hxT
      obtain ⟨j,hj,hxj⟩ := mem_iUnion₂.mp hxT
      have hij : i≠j := fun e=>hi (e ▸ hj)
      exact Set.disjoint_left.mp (hd i (Finset.mem_insert_self _ _) j (Finset.mem_insert_of_mem hj) hij) hxi hxj
    rw [Finset.set_biUnion_insert,Measure.restrict_union hdT hT]
    apply smoothPatch_preparedMaskShell_add_disjoint _ _ (C i) (hC i (Finset.mem_insert_self _ _)) _ _ D hD G
      (H i (Finset.mem_insert_self _ _)) (ih htC hd' (fun j hj=>H j (Finset.mem_insert_of_mem hj)))
    · rw [Measure.restrict_apply (hC i (Finset.mem_insert_self _ _)).compl,compl_inter_self,measure_empty]
    · rw [Measure.restrict_apply (hC i (Finset.mem_insert_self _ _)),hdT.inter_eq,measure_empty]
end
end Falconer
