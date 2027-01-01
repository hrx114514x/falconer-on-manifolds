import Falconer.RenSliceOverlapSelection
import Falconer.RegularClassCounting

namespace Falconer
noncomputable section
open Classical Finset
variable {α ι : Type*} [DecidableEq α] [DecidableEq ι]

/-- Overlap selection on the original indexing labels, allowing
repeated identical tube subsets without losing multiplicities. -/
theorem renOverlap_indexed_selected (U : Finset α) (I : Finset ι)
    (F : ι→Finset α) (w : ι→ℝ) (ρ : ℝ) (hρ : 0≤ρ) (hρ1 : ρ≤1)
    (hU : U.Nonempty) (hw : ∀ i∈I,0≤w i)
    (hsum : ∑ i∈I,w i=1) (hsub : ∀ i∈I,F i⊆U)
    (hcard : ∀ i∈I,ρ*(U.card:ℝ)≤(F i).card) :
    ∃ i∈I,ρ^2/2 ≤ ∑ j∈I.filter (fun j=>(ρ^2/2)*(U.card:ℝ)≤(F i∩F j).card),w j := by
  let T := I.image F
  let W := originalRegularClassWeight I F w
  have hW (A : Finset α) (hA : A∈T) : 0≤W A := by
    unfold W originalRegularClassWeight
    exact Finset.sum_nonneg fun i hi=>hw i (Finset.mem_filter.mp hi).1
  have hWsum : ∑ A∈T,W A=1 := (regular_class_mass_partition I F w).trans hsum
  have hTsub (A : Finset α) (hA : A∈T) : A⊆U := by
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hA
    exact hsub i hi
  have hTcard (A : Finset α) (hA : A∈T) : ρ*(U.card:ℝ)≤A.card := by
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hA
    exact hcard i hi
  obtain ⟨A,hAT,_,hA⟩ := renOverlap_weighted_selected U T W ρ hρ hρ1 hU hW hWsum hTsub hTcard
  obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hAT
  refine ⟨i,hi,?_⟩
  rw [show (I.filter fun j=>(ρ^2/2)*(U.card:ℝ)≤(F i∩F j).card)=
      I.filter (fun j=>F j∈T.filter (fun B=>(ρ^2/2)*(U.card:ℝ)≤(F i∩B).card)) from by
      ext j
      simp only [Finset.mem_filter]
      exact ⟨fun ⟨hj,h⟩=>⟨hj,Finset.mem_image_of_mem F hj,h⟩,fun ⟨hj,_,h⟩=>⟨hj,h⟩⟩]
  rw [←regular_class_mass_fiberwise I F w]
  exact hA

theorem renOverlap_indexed_uniform_selected (U : Finset α) (I : Finset ι)
    (F : ι→Finset α) (ρ : ℝ) (hρ : 0≤ρ) (hρ1 : ρ≤1)
    (hU : U.Nonempty) (hI : I.Nonempty)
    (hsub : ∀ i∈I,F i⊆U) (hcard : ∀ i∈I,ρ*(U.card:ℝ)≤(F i).card) :
    ∃ i∈I,(ρ^2/2)*(I.card:ℝ) ≤
      ((I.filter fun j=>(ρ^2/2)*(U.card:ℝ)≤(F i∩F j).card).card:ℝ) := by
  have hI0 : 0<(I.card:ℝ) := by exact_mod_cast hI.card_pos
  obtain ⟨i,hi,h⟩ := renOverlap_indexed_selected U I F (fun _=>(I.card:ℝ)⁻¹) ρ hρ hρ1 hU
    (fun _ _=>by positivity) (by simp [Finset.sum_const,nsmul_eq_mul,hI0.ne']) hsub hcard
  refine ⟨i,hi,?_⟩
  rw [Finset.sum_const,nsmul_eq_mul,←div_eq_mul_inv] at h
  exact (le_div_iff₀ hI0).mp h

end
end Falconer
