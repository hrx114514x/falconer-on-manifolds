import Falconer.RenSliceOverlapIndexed

namespace Falconer
noncomputable section
open Classical Finset
variable {ι α β : Type*} [DecidableEq ι] [DecidableEq α] [DecidableEq β]

/-- Exact finite original-label overlap selection for product
endpoint subsets. A lower product density suffices, and the chosen
reference is itself in the retained scalar label set. -/
theorem renOverlap_indexed_product_selected
    (I : Finset ι) (P : Finset α) (Q : Finset β)
    (hI : I.Nonempty) (hP : P.Nonempty) (hQ : Q.Nonempty)
    (F : ι→Finset α) (G : ι→Finset β) (ρ : ℝ) (hρ : 0≤ρ) (hρ1 : ρ≤1)
    (hF : ∀ i∈I,F i⊆P) (hG : ∀ i∈I,G i⊆Q)
    (hDensity : ∀ i∈I,ρ*(P.card:ℝ)*Q.card≤(F i).card*(G i).card) :
    ∃ i₀∈I,∃ I'⊆I,i₀∈I' ∧ (ρ^2/2)*(I.card:ℝ)≤I'.card ∧
      ∀ i∈I',(ρ^2/2)*(P.card:ℝ)≤(F i₀∩F i).card ∧
        (ρ^2/2)*(Q.card:ℝ)≤(G i₀∩G i).card := by
  let A := fun i=>(F i).product (G i)
  have hPQ : (P.product Q).Nonempty := by
    obtain ⟨p,hp⟩ := hP
    obtain ⟨q,hq⟩ := hQ
    exact ⟨(p,q),Finset.mem_product.mpr ⟨hp,hq⟩⟩
  have hA (i : ι) (hi : i∈I) : A i⊆P.product Q := by
    intro p hp
    obtain ⟨hp₁,hp₂⟩ := Finset.mem_product.mp hp
    exact Finset.mem_product.mpr ⟨hF i hi hp₁,hG i hi hp₂⟩
  have hd (i : ι) (hi : i∈I) : ρ*((P.product Q).card:ℝ)≤(A i).card := by
    rw [show (P.product Q).card=P.card*Q.card from Finset.card_product _ _,show (A i).card=(F i).card*(G i).card from Finset.card_product _ _,Nat.cast_mul,Nat.cast_mul]
    simpa only [mul_assoc] using hDensity i hi
  obtain ⟨i₀,hi₀,hOverlap⟩ := renOverlap_indexed_uniform_selected (P.product Q) I A ρ hρ hρ1 hPQ hI hA hd
  let I' := I.filter fun i=>(ρ^2/2)*((P.product Q).card:ℝ)≤(A i₀∩A i).card
  have hi₀' : i₀∈I' := by
    apply Finset.mem_filter.mpr ⟨hi₀,?_⟩
    rw [Finset.inter_self]
    exact (mul_le_mul_of_nonneg_right (by nlinarith [mul_le_mul_of_nonneg_left hρ1 hρ]) (Nat.cast_nonneg _)).trans (hd i₀ hi₀)
  refine ⟨i₀,hi₀,I',Finset.filter_subset _ _,hi₀',hOverlap,?_⟩
  intro i hi
  have hiI := (Finset.mem_filter.mp hi).1
  have hh := (Finset.mem_filter.mp hi).2
  have he : A i₀∩A i=(F i₀∩F i).product (G i₀∩G i) := by
    ext p
    constructor
    · intro h
      obtain ⟨h₀,h₁⟩ := Finset.mem_inter.mp h
      obtain ⟨hF₀,hG₀⟩ := Finset.mem_product.mp h₀
      obtain ⟨hF₁,hG₁⟩ := Finset.mem_product.mp h₁
      exact Finset.mem_product.mpr ⟨Finset.mem_inter.mpr ⟨hF₀,hF₁⟩,Finset.mem_inter.mpr ⟨hG₀,hG₁⟩⟩
    · intro h
      obtain ⟨hF,hG⟩ := Finset.mem_product.mp h
      obtain ⟨hF₀,hF₁⟩ := Finset.mem_inter.mp hF
      obtain ⟨hG₀,hG₁⟩ := Finset.mem_inter.mp hG
      exact Finset.mem_inter.mpr ⟨Finset.mem_product.mpr ⟨hF₀,hG₀⟩,Finset.mem_product.mpr ⟨hF₁,hG₁⟩⟩
  rw [he,show (P.product Q).card=P.card*Q.card from Finset.card_product _ _,
    show ((F i₀∩F i).product (G i₀∩G i)).card=(F i₀∩F i).card*(G i₀∩G i).card from Finset.card_product _ _,Nat.cast_mul,Nat.cast_mul] at hh
  have hPF : ((F i₀∩F i).card:ℝ)≤P.card := by exact_mod_cast Finset.card_le_card (Finset.inter_subset_left.trans (hF i₀ hi₀))
  have hQG : ((G i₀∩G i).card:ℝ)≤Q.card := by exact_mod_cast Finset.card_le_card (Finset.inter_subset_left.trans (hG i₀ hi₀))
  have hP0 : 0<(P.card:ℝ) := by exact_mod_cast hP.card_pos
  have hQ0 : 0<(Q.card:ℝ) := by exact_mod_cast hQ.card_pos
  constructor
  · apply (mul_le_mul_right hQ0).mp
    exact (show (ρ^2/2)*(P.card:ℝ)*Q.card≤((F i₀∩F i).card:ℝ)*(G i₀∩G i).card from by
      simpa only [mul_assoc] using hh).trans (mul_le_mul_of_nonneg_left hQG (Nat.cast_nonneg _))
  · apply (mul_le_mul_left hP0).mp
    calc
      _ = (ρ^2/2)*((P.card:ℝ)*Q.card) := by ring
      _ ≤ ((F i₀∩F i).card:ℝ)*(G i₀∩G i).card := hh
      _ ≤ _ := mul_le_mul_of_nonneg_right hPF (Nat.cast_nonneg _)

end
end Falconer
