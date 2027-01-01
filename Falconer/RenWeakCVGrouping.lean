import Falconer.RenWeakCVNetPacking

namespace Falconer
noncomputable section
open Set Metric MeasureTheory
open Classical
open scoped BigOperators RealInnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
 [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Group genuine original selected witness tuples by one common finite
sphere net. Overlap among groups is permitted: the total-count upper
bound charges each possible label tuple only once. -/
theorem renWeakCV_group_witness (μ : Measure E) [μ.IsAddHaarMeasure]
    {m : ℕ} {ι : Type*} (P : Finset E) (T : Fin m → Finset ι)
    (a v : ι → E) (hv : ∀ t, ‖v t‖=1)
    {η Δ δ : ℝ} (hη : 0 < η)
    (hsmall : (m.factorial:ℝ)*(m:ℝ)*(2*η) ≤ Δ/2)
    (hP : ∀ p ∈ P, ∃ f : Fin m → ι,
      (∀ i, f i ∈ T i ∧ ‖renPerpendicular (v (f i)) (p-a (f i))‖ ≤ δ) ∧
      Δ ≤ (renGram (fun i => v (f i))).det) :
    ∃ S : Finset (sphere (0:E) 1),
    ∃ label : ι → sphere (0:E) 1,
    ∃ groups : (Fin m → sphere (0:E) 1) → Finset E,
      (S.card : ℝ) ≤ (2/η+1)^Module.finrank ℝ E ∧
      (∀ t, label t ∈ S ∧ ‖v t-(label t:E)‖ ≤ η) ∧
      (∀ p ∈ P, ∃ q ∈ Fintype.piFinset (fun _ : Fin m => S), p ∈ groups q) ∧
      (∀ q, (groups q).Nonempty → Δ/2 ≤ (renGram (fun i => (q i:E))).det) ∧
      (∀ q p, p ∈ groups q → p ∈ P ∧ ∀ i, ∃ t ∈ T i,
        label t = q i ∧ ‖renPerpendicular (v t) (p-a t)‖ ≤ δ) ∧
      (∀ K : ℝ, (∀ q ∈ Fintype.piFinset (fun _ : Fin m => S),
        (groups q).Nonempty → ((groups q).card:ℝ) ≤ K) →
        0 ≤ K → (P.card:ℝ) ≤ (S.card:ℝ)^m*K) := by
  obtain ⟨S,hS,hn⟩ := renWeakCV_direction_net μ hη
  choose label hlS hl using fun t => hn (v t) (hv t)
  let groups := fun q : Fin m → sphere (0:E) 1 =>
    P.filter (fun p => ∃ f : Fin m → ι,
      (∀ i, f i ∈ T i ∧ label (f i)=q i ∧ ‖renPerpendicular (v (f i)) (p-a (f i))‖ ≤ δ) ∧
      Δ ≤ (renGram (fun i => v (f i))).det)
  have hcov : ∀ p ∈ P, ∃ q ∈ Fintype.piFinset (fun _ : Fin m => S), p ∈ groups q := by
    intro p hp
    obtain ⟨f,hf,hg⟩ := hP p hp
    refine ⟨fun i => label (f i),Fintype.mem_piFinset.mpr (fun i => hlS _),?_⟩
    exact Finset.mem_filter.mpr ⟨hp,f,fun i => ⟨(hf i).1,rfl,(hf i).2⟩,hg⟩
  refine ⟨S,label,groups,hS,fun t => ⟨hlS t,hl t⟩,hcov,?_,?_,?_⟩
  · rintro q ⟨p,hp⟩
    obtain ⟨_,f,hf,hg⟩ := Finset.mem_filter.mp hp
    apply renWeakCV_net_gram (fun i => v (f i)) (fun i => (q i:E)) hη.le
      (fun i => hv _) (fun i => by simpa [mem_sphere,dist_zero_right] using (q i).property) _ hg hsmall
    intro i
    change ‖v (f i)-(q i:E)‖ ≤ η
    rw [← (hf i).2.1]
    exact hl _
  · intro q p hp
    obtain ⟨hp',f,hf,hg⟩ := Finset.mem_filter.mp hp
    exact ⟨hp',fun i => ⟨f i,(hf i).1,(hf i).2⟩⟩
  · intro K hK hK0
    let Q := Fintype.piFinset (fun _ : Fin m => S)
    have hsub : P ⊆ Q.biUnion groups := by
      intro p hp
      exact Finset.mem_biUnion.mpr (hcov p hp)
    calc
      _ ≤ ((Q.biUnion groups).card:ℝ) := by exact_mod_cast Finset.card_le_card hsub
      _ ≤ ∑ q ∈ Q, ((groups q).card:ℝ) := by exact_mod_cast Finset.card_biUnion_le
      _ ≤ ∑ _q ∈ Q, K := by
        apply Finset.sum_le_sum
        intro q hq
        by_cases h : (groups q).Nonempty
        · exact hK q hq h
        · have he := Finset.not_nonempty_iff_eq_empty.mp h
          simpa [he] using hK0
      _ = _ := by simp [Q,Fintype.card_piFinset,nsmul_eq_mul]

end
end Falconer
