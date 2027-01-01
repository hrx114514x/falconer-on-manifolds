import Falconer.ActualSequencePreparedMaskShellGlue
import Falconer.SmoothPatchRankLocusLaw
open Set Metric MeasureTheory Filter
open scoped ENNReal
namespace Falconer
noncomputable section
theorem actual_sequencePreparedMaskShell_zero {X : Type*} [MeasurableSpace X]
    (D : X→ℝ) (G : ℕ→Set (X)) : ActualSequencePreparedMaskShell (fun _=>0) D G := by
  refine ⟨fun _=>∅,fun _=>⟨MeasurableSet.empty,empty_subset _⟩,fun _ _=>0,
    fun _=>measurable_const,fun _ _=>zero_le _,fun _ p hp=>False.elim hp,
    0,1,0,1,le_rfl,zero_lt_one,le_rfl,zero_lt_one,?_,?_⟩
  · simp
  · intro n
    simp [spatialMeasureFourier]
theorem actual_sequencePreparedMaskShell_mono {X : Type*} [MeasurableSpace X]
    (m : ℕ→Measure X) (D : X→ℝ) (G G' : ℕ→Set (X))
    (h : ∀ N,G N⊆G' N) (H : ActualSequencePreparedMaskShell m D G) :
    ActualSequencePreparedMaskShell m D G' := by
  obtain ⟨K,hK,rest⟩ := H
  exact ⟨K,fun N=>⟨(hK N).1,(hK N).2.trans (h N)⟩,rest⟩
theorem actual_sequencePreparedMaskShell_smul {X : Type*} [MeasurableSpace X]
    (m : ℕ→Measure X) [∀ N,IsFiniteMeasure (m N)] (D : X→ℝ) (G : ℕ→Set (X))
    (c : ℝ≥0∞) (hc : c≠⊤) (H : ActualSequencePreparedMaskShell m D G) :
    ActualSequencePreparedMaskShell (fun N=>c•m N) D G := by
  obtain ⟨K,hK,b,hb,hbl,hbK,A,e,B,γ,hA,he,hB,hγ,hR,hS⟩ := H
  refine ⟨K,hK,b,hb,hbl,hbK,c.toReal*A,e,c.toReal^2*B,γ,by positivity,he,by positivity,hγ,?_,?_⟩
  · intro N
    rw [Measure.smul_apply,smul_eq_mul]
    refine (mul_le_mul_left' (hR N) _).trans_eq ?_
    rw [←ENNReal.ofReal_toReal hc,←ENNReal.ofReal_mul ENNReal.toReal_nonneg,mul_assoc,ENNReal.toReal_ofReal ENNReal.toReal_nonneg]
  · intro n
    let N := n+1
    let R := (2:ℝ)^N
    change (∫⁻ r in Icc (R/2) (2*R),ENNReal.ofReal (‖spatialMeasureFourier (((c•m N).withDensity (b N)).map D) r‖^2))≤_
    rw [withDensity_smul_measure,Measure.map_smul]
    letI : IsFiniteMeasure ((m N).withDensity (b N)) :=
      charged_bounded_density_finite _ _ 1 (by simp) (hbl N)
    let τ := ((m N).withDensity (b N)).map D
    letI : IsFiniteMeasure τ := Measure.isFiniteMeasure_map _ _
    simp_rw [ENNReal.ofReal_pow (norm_nonneg _),ofReal_norm_eq_enorm]
    rw [smoothPatch_fourier_shell_smul τ c hc _]
    have hSN := hS n
    simp_rw [ENNReal.ofReal_pow (norm_nonneg _),ofReal_norm_eq_enorm] at hSN
    refine (mul_le_mul_left' hSN _).trans_eq ?_
    rw [←ENNReal.ofReal_toReal hc,←ENNReal.ofReal_pow ENNReal.toReal_nonneg,
      ←ENNReal.ofReal_mul (sq_nonneg _),mul_assoc,ENNReal.toReal_ofReal ENNReal.toReal_nonneg]
theorem actual_sequencePreparedMaskShell_finset_restrict {X I : Type*} [MeasurableSpace X]
    (m : ℕ→Measure X) [∀ N,IsFiniteMeasure (m N)] (D : X→ℝ) (hD : Measurable D)
    (G : ℕ→Set (X)) (s : Finset I) (C : I→Set (X))
    (hC : ∀ i∈s,MeasurableSet (C i))
    (hd : ∀ i∈s,∀ j∈s,i≠j→Disjoint (C i) (C j))
    (H : ∀ i∈s,ActualSequencePreparedMaskShell (fun N=>(m N).restrict (C i)) D G) :
    ActualSequencePreparedMaskShell (fun N=>(m N).restrict (⋃ i∈s,C i)) D G := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using actual_sequencePreparedMaskShell_zero D G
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
    simp_rw [Finset.set_biUnion_insert,Measure.restrict_union hdT hT]
    apply actual_sequencePreparedMaskShell_add_disjoint _ _ (C i) (hC i (Finset.mem_insert_self _ _)) _ _ D hD G
      (H i (Finset.mem_insert_self _ _)) (ih htC hd' (fun j hj=>H j (Finset.mem_insert_of_mem hj)))
    · intro N
      rw [Measure.restrict_apply (hC i (Finset.mem_insert_self _ _)).compl,compl_inter_self,measure_empty]
    · intro N
      rw [Measure.restrict_apply (hC i (Finset.mem_insert_self _ _)),hdT.inter_eq,measure_empty]
theorem actual_variablePreparedMaskShell_finite_partition {X I:Type*} [MeasurableSpace X]
    (m:Measure X) (D:X→ℝ) (hD:Measurable D) (nθ:ℕ)
    (Γ G:ℕ→Set X) (hΓ:∀ N,MeasurableSet (Γ N))
    (s:Finset I) (C:I→Set X) (hC:∀ i∈s,MeasurableSet (C i))
    (hd:∀ i∈s,∀ j∈s,i≠j→Disjoint (C i) (C j))
    (hcov:∀ N,Γ N⊆⋃ i∈s,C i)
    (hfin:∀ N,IsFiniteMeasure ((m.restrict (Γ N)).withDensity (fun x=>ENNReal.ofReal ((D x)^(-(nθ:ℝ)/2)))))
    (H:∀ i∈s,ActualVariablePreparedMaskShell (m.restrict (C i)) D nθ Γ G) :
    ActualVariablePreparedMaskShell m D nθ Γ G := by
  let M := fun N=>(m.restrict (Γ N)).withDensity (fun x=>ENNReal.ofReal ((D x)^(-(nθ:ℝ)/2)))
  letI : ∀ N,IsFiniteMeasure (M N) := hfin
  have hEach : ∀ i∈s,ActualSequencePreparedMaskShell (fun N=>(M N).restrict (C i)) D G := by
    intro i hi
    have H' : ActualSequencePreparedMaskShell
      (fun N=>((m.restrict (C i)).restrict (Γ N)).withDensity (fun x=>ENNReal.ofReal ((D x)^(-(nθ:ℝ)/2)))) D G :=
      H i hi
    convert H' using 1
    funext N
    dsimp [M]
    rw [restrict_withDensity (hC i hi),Measure.restrict_restrict (hC i hi),Measure.restrict_restrict (hΓ N),inter_comm]
  have HH := actual_sequencePreparedMaskShell_finset_restrict M D hD G s C hC hd hEach
  have heq : (fun N=>(M N).restrict (⋃ i∈s,C i))=M := by
    funext N
    dsimp [M]
    rw [restrict_withDensity (s.measurableSet_biUnion hC),
      Measure.restrict_restrict (s.measurableSet_biUnion hC),inter_eq_right.mpr (hcov N)]
  rw [heq] at HH
  exact HH
end
end Falconer
