import Falconer.RenScalarClassNormalize

namespace Falconer
noncomputable section
open Finset Set
open scoped BigOperators
open Classical
set_option maxHeartbeats 2000000
variable {ι κ ω : Type*} [Fintype ι] [Fintype κ] [Fintype ω]

/-- Finite weighted inverse Markov selection; original arbitrary labels,
including repeated real sample values, stay distinct. -/
theorem renWeighted_good_indices (w f : ω→ℝ)
    (hw : ∀i,0≤w i) (ht : ∑i,w i≤1)
    {L M : ℝ} (hL : 0<L) (hM : 0<M) (hf : ∀i,f i≤M)
    (H : L≤∑i,w i*f i) :
    L/(2*M)≤∑i∈Finset.univ.filter (fun i=>L/2≤f i),w i := by
  let G := Finset.univ.filter (fun i=>L/2≤f i)
  let B := Finset.univ.filter (fun i=>¬ L/2≤f i)
  have hB : ∑i∈B,w i≤1 :=
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun i _ _=>hw i)).trans ht
  have hsum : ∑i,w i*f i ≤ (∑i∈G,w i)*M + L/2 := by
    rw [←Finset.sum_filter_add_sum_filter_not (s:=Finset.univ) (p:=fun i=>L/2≤f i)]
    apply add_le_add
    · rw [Finset.sum_mul]
      exact Finset.sum_le_sum fun i _=>mul_le_mul_of_nonneg_left (hf i) (hw i)
    · calc
        _ ≤ ∑i∈B,w i*(L/2) := by
          apply Finset.sum_le_sum
          intro i hi
          exact mul_le_mul_of_nonneg_left (not_le.mp (Finset.mem_filter.mp hi).2).le (hw i)
        _ ≤ _ := by rw [←Finset.sum_mul]; exact (mul_le_mul_of_nonneg_right hB (by positivity)).trans_eq (one_mul _)
  apply (div_le_iff₀ (by positivity : 0<2*M)).mpr
  have H' := H.trans hsum
  change L≤(∑i∈G,w i)*M+L/2 at H'
  nlinarith

theorem renAffineCollision_class_uniform (w x : ι→ℝ) (label : ι→κ)
    (hw : ∀i,0≤w i) (ht : ∑i,w i=1) (p : κ×κ)
    {h : ℝ} (hh : 0<h) (y : ℝ) :
    renCollisionMass (renPairMassPart w label p) (renPairAffine x y) h 0≤
      5*renCollisionMass w x h 0 := by
  apply le_trans _ (renAffineCollision_uniform w x hw ht hh y)
  have H := renCollisionMass_weight_bound (renPairMassPart w label p) (renPairWeight w)
    (renPairAffine x y) (renPairMassPart_nonneg w label hw p) (renPairWeight_nonneg w hw)
    (C:=1) zero_le_one (fun q=>by simpa using renPairMassPart_le w label hw p q) h 0
  simpa using H

/-- Actual high averaged original-law affine collision selects one pair
of non-tail regular density classes and a quantitative mass of original
multiplier labels. The lower collision and tail cutoff are explicit. -/
theorem renDyadicCollision_good (w x : ι→ℝ) (u y : ω→ℝ)
    (hw : ∀i,0≤w i) (ht : ∑i,w i=1) (hu : ∀j,0≤u j) (hut : ∑j,u j≤1)
    (J : ℕ) (label : ι→Fin (J+1))
    (hlabel : ∀i,if (label i).val=J then w i≤renDyadicWeightFloor J
      else renDyadicWeightFloor ((label i).val+1)<w i ∧ w i≤renDyadicWeightFloor (label i).val)
    {h η : ℝ} (hh : 0<h) (hη : 0<η)
    (hC : 0<renCollisionMass w x h 0)
    (hTail : ((Fintype.card ι:ℝ)*renDyadicWeightFloor J)^2 <
      η*renCollisionMass w x h 0/(22*(J+1:ℝ)^4))
    (H : η*renCollisionMass w x h 0≤
      ∑j,u j*renCollisionMass (renPairWeight w) (renPairAffine x (y j)) h 0) :
    ∃ p : Fin (J+1)×Fin (J+1), p.1.val≠J ∧ p.2.val≠J ∧
      let G := Finset.univ.filter (fun j=>
        η*renCollisionMass w x h 0/(22*(J+1:ℝ)^4)≤
          renCollisionMass (renPairMassPart w label p) (renPairAffine x (y j)) h 0)
      η/(110*(J+1:ℝ)^4)≤∑j∈G,u j := by
  let C := renCollisionMass w x h 0
  let D := 11*(J+1:ℝ)^4
  have hD : 0<D := by positivity
  obtain ⟨p,hp⟩ := renAffineCollision_select_classes w x u y hw hu label hh H
  rw [Fintype.card_fin,Nat.cast_add,Nat.cast_one] at hp
  let f := fun j=>renCollisionMass (renPairMassPart w label p) (renPairAffine x (y j)) h 0
  have hE : η*C/D≤∑j,u j*f j := by
    apply (div_le_iff₀ hD).mpr
    exact hp.trans_eq (mul_comm _ _)
  have hF : ∀j,f j≤5*C := fun j=>renAffineCollision_class_uniform w x label hw ht p hh (y j)
  have hGood := renWeighted_good_indices u f hu hut (L:=η*C/D) (M:=5*C)
    (by positivity) (by positivity) hF hE
  let G := Finset.univ.filter (fun j=>η*C/D/2≤f j)
  have hG : η/(110*(J+1:ℝ)^4)≤∑j∈G,u j := by
    have he : η*C/D/(2*(5*C))=η/(110*(J+1:ℝ)^4) := by
      dsimp [D]
      field_simp [hC.ne']
      ring
    exact he ▸ hGood
  have hGn : G.Nonempty := by
    by_contra hne
    have he : G=∅ := Finset.not_nonempty_iff_eq_empty.mp hne
    rw [he,Finset.sum_empty] at hG
    have hh' : 0<η/(110*(J+1:ℝ)^4) := by positivity
    linarith
  obtain ⟨j,hj⟩ := hGn
  have HE := (mem_filter.mp hj).2
  have he : η*C/D/2=η*C/(22*(J+1:ℝ)^4) := by rw [div_div]; congr 1; dsimp [D]; ring
  have nt := renDyadicWeight_selected_nontail w x hw ht J label
    (fun i hi=>by simpa [hi] using hlabel i) p h (y j)
    (hTail.trans_le (he ▸ HE))
  refine ⟨p,nt.1,nt.2,?_⟩
  change η/(110*(J+1:ℝ)^4)≤∑j∈Finset.univ.filter (fun j=>η*C/(22*(J+1:ℝ)^4)≤f j),u j
  simpa [G,he] using hG

theorem renCollisionMass_fintype_irrel {α : Type*} (F F' : Fintype α) (w x : α→ℝ) (h a : ℝ) :
    @renCollisionMass α F w x h a=@renCollisionMass α F' w x h a := by
  rw [Subsingleton.elim F F']

/-- A selected good multiplier gives high unweighted approximate
additive energy of the two actual regular class subtypes. -/
theorem renDyadicCollision_unweighted (w x : ι→ℝ) (hw : ∀i,0≤w i) (ht : ∑i,w i=1)
    (J : ℕ) (label : ι→Fin (J+1))
    (hlabel : ∀i,if (label i).val=J then w i≤renDyadicWeightFloor J
      else renDyadicWeightFloor ((label i).val+1)<w i ∧ w i≤renDyadicWeightFloor (label i).val)
    (p : Fin (J+1)×Fin (J+1)) (hp1 : p.1.val≠J) (hp2 : p.2.val≠J)
    {h η y : ℝ} (hh : 0<h) (hη : 0<η)
    (hC : 0<renCollisionMass w x h 0)
    (H : η*renCollisionMass w x h 0≤
      renCollisionMass (renPairMassPart w label p) (renPairAffine x y) h 0) :
    η/16 *((Fintype.card {i : ι // label i=p.1}:ℝ)*
      Fintype.card {j : ι // label j=p.2})^(3/2:ℝ) ≤
      renCollisionMass (fun _ : ({i : ι // label i=p.1}×{j : ι // label j=p.2})=>1)
        (fun q=>x q.1+y*x q.2) h 0 := by
  let U := renDyadicWeightFloor p.1.val
  let V := renDyadicWeightFloor p.2.val
  let M := (Fintype.card {i : ι // label i=p.1}:ℝ)
  let N := (Fintype.card {j : ι // label j=p.2}:ℝ)
  let C := renCollisionMass w x h 0
  have hU : 0<U := renDyadicWeightFloor_pos _
  have hV : 0<V := renDyadicWeightFloor_pos _
  obtain ⟨hUM,hUM2⟩ := renDyadicWeight_class_upper w x hw ht J label hlabel p.1 hp1 hh.le
  obtain ⟨hVN,hVN2⟩ := renDyadicWeight_class_upper w x hw ht J label hlabel p.2 hp2 hh.le
  have Hnorm := renDyadicClass_energy_normalizer hU.le hV.le
    (show 0≤M by positivity) (show 0≤N by positivity) hC.le hUM hVN hUM2 hVN2
  have h₁ (i : ι) (hi : label i=p.1) : w i≤U := by
    have H' := hlabel i
    rw [hi,if_neg hp1] at H'
    exact H'.2
  have h₂ (i : ι) (hi : label i=p.2) : w i≤V := by
    have H' := hlabel i
    rw [hi,if_neg hp2] at H'
    exact H'.2
  have H' := H.trans (renAffineCollision_class_unweighted w x label hw p hU.le hV.le h₁ h₂ h y)
  rw [renAffineCollision_mask_subtype w x label p h y] at H'
  have HN := mul_le_mul_of_nonneg_left Hnorm (show 0≤η/16 by positivity)
  rw [show η/16*((U*V)^2*(M*N)^(3/2:ℝ))=(U*V)^2*(η/16*(M*N)^(3/2:ℝ)) by ring,
    show η/16*(16*renCollisionMass w x h 0)=η*renCollisionMass w x h 0 by ring] at HN
  have HH := le_of_mul_le_mul_left (HN.trans H') (show 0<(U*V)^2 by positivity)
  exact HH.trans_eq (renCollisionMass_fintype_irrel _ _ _ _ _ _)

end
end Falconer
