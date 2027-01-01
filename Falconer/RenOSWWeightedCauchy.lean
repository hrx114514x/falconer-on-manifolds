import Falconer.RenLiLocalGrowth

namespace Falconer
noncomputable section
open Set Finset Metric
open scoped BigOperators
open Classical

/-- Original weighted collision mass at width 2δ. -/
def renOSW_collision {ι : Type*} [Fintype ι] (w z : ι→ℝ) (δ : ℝ) : ℝ :=
  ∑ i,∑ j,if |z i-z j|≤2*δ then w i*w j else 0

/-- Any genuine covering of the whole original finite law pays at
least its reciprocal collision mass by Cauchy-Schwarz on assigned
centers. No equal sample weights are needed. -/
theorem renOSW_weighted_cover_cauchy {ι : Type*} [Fintype ι]
    (w z : ι→ℝ) {δ : ℝ} (T : Finset ℝ)
    (hw : ∀ i,0≤w i) (ht : ∑ i,w i=1)
    (hT : ∀ i,∃ t∈T,dist (z i) t≤δ) :
    1≤(T.card:ℝ)*renOSW_collision w z δ := by
  choose f hf hfd using hT
  let u (t:ℝ) := ∑ i,if f i=t then w i else 0
  have hsum : ∑ t∈T,u t=1 := by
    unfold u
    rw [Finset.sum_comm,←ht]
    apply Finset.sum_congr rfl
    intro i hi
    rw [Finset.sum_eq_single (f i)]
    · rw [if_pos rfl]
    · intro t ht' htne
      rw [if_neg (Ne.symm htne)]
    · exact fun h=>(h (hf i)).elim
  have henergy : ∑ t∈T,(u t)^2 ≤ renOSW_collision w z δ := by
    calc
      _ = ∑ t∈T,∑ i,∑ j,if f i=t ∧ f j=t then w i*w j else 0 := by
        apply Finset.sum_congr rfl
        intro t ht'
        unfold u
        rw [pow_two,Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro i hi
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j hj
        by_cases hi' : f i=t <;> by_cases hj' : f j=t <;> simp only [hi',hj',if_true, if_false,true_and,false_and,mul_zero,zero_mul]
      _ = ∑ i,∑ j,∑ t∈T,if f i=t ∧ f j=t then w i*w j else 0 := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro i hi
        exact Finset.sum_comm
      _ ≤ _ := by
        unfold renOSW_collision
        apply Finset.sum_le_sum
        intro i hi
        apply Finset.sum_le_sum
        intro j hj
        by_cases hij : f i=f j
        · have htri := dist_triangle (z i) (f i) (z j)
          rw [hij,dist_comm (f j) (z j),Real.dist_eq] at htri
          have hi' := hfd i
          rw [hij] at hi'
          have hc : |z i-z j|≤2*δ := by linarith [hfd j]
          rw [if_pos hc,Finset.sum_eq_single (f i)]
          · simp [hij]
          · intro t ht' hne
            simp [←hij,Ne.symm hne]
          · exact fun h=>(h (hf i)).elim
        · have hzero : (∑ t∈T,if f i=t ∧ f j=t then w i*w j else 0)=0 := by
            apply Finset.sum_eq_zero
            intro t ht'
            rw [if_neg (fun h=>hij (h.1.trans h.2.symm))]
          rw [hzero]
          split
          · exact mul_nonneg (hw i) (hw j)
          · exact le_rfl
  have hc : (∑ t∈T,u t)^2≤(T.card:ℝ)*∑ t∈T,(u t)^2 := sq_sum_le_card_mul_sum_sq
  rw [hsum,one_pow] at hc
  exact hc.trans (mul_le_mul_of_nonneg_left henergy (by positivity))

/-- A true finite separated subset of the original projected image,
paying reciprocal original collision energy. -/
theorem renOSW_weighted_projected_net {ι : Type*} [Fintype ι]
    (w z : ι→ℝ) {δ K : ℝ} (hδ : 0≤δ) (hK : 0<K)
    (hw : ∀ i,0≤w i) (ht : ∑ i,w i=1)
    (hE : renOSW_collision w z δ≤K) :
    ∃ T:Finset ℝ,(T:Set ℝ)⊆Set.range z ∧
      (∀ x∈T,∀ y∈T,x≠y→δ < |x-y|) ∧ 1/K≤(T.card:ℝ) := by
  let P := Finset.univ.image z
  obtain ⟨T,hTP,hsep,hcover⟩ := renLi_maximal_separated_net P hδ
  have h := renOSW_weighted_cover_cauchy w z T hw ht
    (fun i=>hcover (z i) (Finset.mem_image_of_mem z (Finset.mem_univ i)))
  have h' := h.trans (mul_le_mul_of_nonneg_left hE (show 0≤(T.card:ℝ) by positivity))
  refine ⟨T,?_,hsep,(div_le_iff₀ hK).mpr h'⟩
  intro t ht'
  obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp (hTP ht')
  exact ⟨i,rfl⟩

end
end Falconer
