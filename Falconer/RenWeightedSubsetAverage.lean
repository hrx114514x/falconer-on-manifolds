import Falconer.RenOriginalUniformParentRetain

namespace Falconer
noncomputable section
open Classical Finset
open scoped BigOperators
variable {X : Type*} [DecidableEq X]

/-- Greedy weighted thinning of a finite collection to any number
of children preserves the cardinality fraction of nonnegative mass. -/
theorem renWeighted_subset_average (S : Finset X) (f : X→ℝ) (k : ℕ)
  (hf : ∀ x∈S,0 ≤ f x) (hk : k ≤ S.card) :
  ∃ A⊆S,A.card=k ∧ (k:ℝ)*(∑ x∈S,f x) ≤ (S.card:ℝ)*(∑ x∈A,f x) := by
  classical
  induction' S using Finset.strongInductionOn with S ih generalizing k
  by_cases he : k=S.card
  · exact ⟨S,Subset.rfl,he.symm,by rw [he]⟩
  have hS : S.Nonempty := by
    apply Finset.card_pos.mp
    omega
  obtain ⟨x,hx,hmin⟩ := Finset.exists_min_image S f hS
  let S' := S.erase x
  have hsub : S'⊂S := Finset.erase_ssubset hx
  have hcard : S'.card+1=S.card := by unfold S'; rw [Finset.card_erase_of_mem hx]; omega
  have hk' : k≤S'.card := by omega
  have hSsub : S'⊆S := Finset.erase_subset _ _
  obtain ⟨A,hA,hAk,hAvg⟩ := ih S' hsub k (fun y hy=>hf y (hSsub hy)) hk'
  have hsum : (∑ y∈S',f y)+f x=∑ y∈S,f y := Finset.sum_erase_add _ _ hx
  have hminsum : (S'.card:ℝ)*f x≤∑ y∈S',f y := by
    calc
      _ = ∑ _y∈S',f x := by simp [nsmul_eq_mul]
      _ ≤ _ := Finset.sum_le_sum (fun y hy=>hmin y (hSsub hy))
  have hcardR : (S'.card:ℝ)+1=S.card := by exact_mod_cast hcard
  have hAvg' : (S'.card:ℝ)*(∑ y∈S,f y)≤(S.card:ℝ)*(∑ y∈S',f y) := by
    rw [←hsum,←hcardR]
    nlinarith
  refine ⟨A,hA.trans hSsub,hAk,?_⟩
  by_cases h0 : S'.card=0
  · have : k=0 := by omega
    rw [this] at hAk ⊢
    simp [Finset.card_eq_zero.mp hAk]
  have hpos : 0<(S'.card:ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero h0)
  apply (le_of_mul_le_mul_left _ hpos)
  calc
    _ = (k:ℝ)*((S'.card:ℝ)*(∑ y∈S,f y)) := by ring
    _ ≤ (k:ℝ)*((S.card:ℝ)*(∑ y∈S',f y)) := mul_le_mul_of_nonneg_left hAvg' (Nat.cast_nonneg _)
    _ = (S.card:ℝ)*((k:ℝ)*(∑ y∈S',f y)) := by ring
    _ ≤ (S.card:ℝ)*((S'.card:ℝ)*(∑ y∈A,f y)) := mul_le_mul_of_nonneg_left hAvg (Nat.cast_nonneg _)
    _ = _ := by ring

end
end Falconer
