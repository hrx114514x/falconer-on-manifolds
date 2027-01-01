import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic

open Set
namespace Falconer

/-- A continuous path that starts inside an open set and leaves it meets the
boundary at its first exit. -/
theorem exists_first_exit {X : Type*} [TopologicalSpace X]
    {a b : ℝ} {f : ℝ → X} {U : Set X}
    (hU : IsOpen U) (hf : ContinuousOn f (Icc a b)) (ha : f a ∈ U)
    (hout : ∃ t ∈ Icc a b, f t ∉ U) :
    ∃ c ∈ Ioc a b, (∀ t ∈ Ico a c, f t ∈ U) ∧ f c ∈ closure U ∧ f c ∉ U := by
  classical
  let B := Icc a b ∩ f ⁻¹' Uᶜ
  have hB : IsCompact B := by
    obtain ⟨V,hV,hEq⟩ := continuousOn_iff_isClosed.mp hf Uᶜ hU.isClosed_compl
    change IsCompact (Icc a b ∩ f ⁻¹' Uᶜ)
    rw [inter_comm, hEq, inter_comm]
    exact isCompact_Icc.inter_right hV
  obtain ⟨t, ht, hto⟩ := hout
  obtain ⟨c, hc, hmin⟩ := hB.exists_isLeast ⟨t,ht,hto⟩
  have hcI : c ∈ Icc a b := hc.1
  have hco : f c ∉ U := hc.2
  have hac : a < c := lt_of_le_of_ne hcI.1 (by intro h; subst c; exact hco ha)
  have hprev : ∀ t ∈ Ico a c, f t ∈ U := by
    intro t hti
    by_contra hbad
    exact (not_le_of_gt hti.2) (hmin (show t ∈ B from ⟨⟨hti.1,hti.2.le.trans hcI.2⟩,hbad⟩))
  have hsub : Ico a c ⊆ Icc a b := fun _ ht => ⟨ht.1,ht.2.le.trans hcI.2⟩
  have hcl : c ∈ closure (Ico a c) := by rw [closure_Ico hac.ne]; exact ⟨hac.le,le_rfl⟩
  have hm : f c ∈ closure (f '' Ico a c) := ((hf c hcI).mono hsub).mem_closure_image hcl
  exact ⟨c,⟨hac,hcI.2⟩,hprev,closure_mono (image_subset_iff.mpr hprev) hm,hco⟩

end Falconer
