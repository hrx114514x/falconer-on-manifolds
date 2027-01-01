import Falconer.RenWeightedParentBin

namespace Falconer
noncomputable section
open Classical Finset
variable {X Y U : Type*} [DecidableEq X] [DecidableEq Y] [DecidableEq U]

set_option maxHeartbeats 1200000 in
/-- Global parent-fiber selection by total incidence weight, not
unweighted tube count. In particular the same parent bin works for
many original points and every remaining point keeps a controlled
fraction of its original, fixed fine degree. -/
theorem ren_global_parent_incidence_bin
    (P : Finset X) (T : Finset Y) (F : X → Finset Y) (π : Y → U) (D : ℕ)
    (hP : P.Nonempty) (hD : 0<D)
    (hF : ∀ p∈P, F p⊆T ∧ (F p).card=D) :
    ∃ (P' : Finset X) (G : X → Finset Y) (B : Finset U) (L : ℕ),
      P'.Nonempty ∧ P'⊆P ∧ 0<L ∧
      (P.card:ℝ)≤(2*(Nat.log 2 T.card+1:ℕ))*P'.card ∧
      B⊆T.image π ∧ L*B.card≤T.card ∧
      (∀ u∈B, (renParentFibre T π u).card<2*L) ∧
      (∀ p∈P', G p⊆F p ∧ (D:ℝ)≤(2*(Nat.log 2 T.card+1:ℕ))*(G p).card ∧
        (G p).image π⊆B) := by
  let E := (P ×ˢ T).filter fun z => z.2∈F z.1
  let bin : Y → ℕ := fun t => Nat.log 2 (renParentFibre T π (π t)).card
  let J := E.image (fun z => bin z.2)
  let block := fun j => E.filter fun z => bin z.2=j
  have hE : E.Nonempty := by
    obtain ⟨p,hp⟩ := hP
    obtain ⟨t,ht⟩ := Finset.card_pos.mp (by rw [(hF p hp).2]; exact hD)
    exact ⟨(p,t),Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hp,(hF p hp).1 ht⟩,ht⟩⟩
  have hJsub : J⊆Finset.range (Nat.log 2 T.card+1) := by
    intro j hj
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hj
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.log_mono_right
      (Finset.card_filter_le _ _)))
  obtain ⟨j,hj,hmax⟩ := Finset.exists_max_image J (fun j => (block j).card) (hE.image _)
  let L := 2^j
  let B := (T.image π).filter fun u => Nat.log 2 (renParentFibre T π u).card=j
  let G := fun p => (F p).filter fun t => π t∈B
  let A : ℝ := (Nat.log 2 T.card+1:ℕ)
  have hA : 1≤A := by dsimp [A]; push_cast; linarith [show 0≤(Nat.log 2 T.card:ℝ) by positivity]
  have hL : 0<L := by dsimp [L]; positivity
  have hBsub : B⊆T.image π := Finset.filter_subset _ _
  have hb (u : U) (hu : u∈B) :
      L≤(renParentFibre T π u).card ∧ (renParentFibre T π u).card<2*L := by
    obtain ⟨hU,hj'⟩ := Finset.mem_filter.mp hu
    obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hU
    have hnon : (renParentFibre T π (π t)).Nonempty := ⟨t,Finset.mem_filter.mpr ⟨ht,rfl⟩⟩
    have hlo := Nat.pow_log_le_self 2 hnon.card_pos.ne'
    have hhi := Nat.lt_pow_succ_log_self (by norm_num : 1<2) (renParentFibre T π (π t)).card
    rw [hj'] at hlo hhi
    exact ⟨hlo,by simpa [L,pow_succ,mul_comm] using hhi⟩
  have hglobal : L*B.card≤T.card := by
    calc
      _ = ∑ _u∈B,L := by simp [Nat.mul_comm]
      _ ≤ ∑ u∈B,(renParentFibre T π u).card := Finset.sum_le_sum fun u hu => (hb u hu).1
      _ ≤ ∑ u∈T.image π,(renParentFibre T π u).card :=
        Finset.sum_le_sum_of_subset_of_nonneg hBsub (fun _ _ _ => Nat.zero_le _)
      _ = _ := (Finset.card_eq_sum_card_image π T).symm
  have hEcard : E.card=P.card*D := by
    simp only [E,Finset.card_eq_sum_ones,Finset.sum_filter,Finset.sum_product]
    have he : ∀ p∈P, (∑ t∈T, if t∈F p then (1:ℕ) else 0)=D := by
      intro p hp
      rw [←Finset.sum_filter]
      have hh : T.filter (fun t => t∈F p)=F p := by
        ext t
        simp only [Finset.mem_filter]
        exact ⟨And.right,fun ht => ⟨(hF p hp).1 ht,ht⟩⟩
      rw [hh,←Finset.card_eq_sum_ones,(hF p hp).2]
    rw [Finset.sum_congr rfl he]
    simp
  have hbcard : E.card≤(Nat.log 2 T.card+1)*(block j).card := by
    calc
      _ = ∑ k∈J,(block k).card := Finset.card_eq_sum_card_image (fun z => bin z.2) E
      _ ≤ ∑ _k∈J,(block j).card := Finset.sum_le_sum hmax
      _ = J.card*(block j).card := by simp [Nat.mul_comm]
      _ ≤ _ := Nat.mul_le_mul_right _ (by simpa using Finset.card_le_card hJsub)
  have hblock : (block j).card=∑ p∈P,(G p).card := by
    have he : block j = (P ×ˢ T).filter fun z => z.2∈G z.1 := by
      ext z
      simp only [block,E,G,B,Finset.mem_filter,Finset.mem_product,bin]
      constructor
      · rintro ⟨⟨⟨hp,ht⟩,hF'⟩,hj'⟩
        exact ⟨⟨hp,ht⟩,hF',Finset.mem_image.mpr ⟨z.2,ht,rfl⟩,hj'⟩
      · rintro ⟨⟨hp,ht⟩,hF',hB,hj'⟩
        exact ⟨⟨⟨hp,ht⟩,hF'⟩,hj'⟩
    rw [he]
    simp only [Finset.card_eq_sum_ones,Finset.sum_filter,Finset.sum_product]
    apply Finset.sum_congr rfl
    intro p hp
    rw [←Finset.sum_filter]
    have hh : T.filter (fun t => t∈G p)=G p := by
      ext t
      simp only [Finset.mem_filter]
      exact ⟨And.right,fun ht => ⟨(hF p hp).1 (Finset.mem_filter.mp ht).1,ht⟩⟩
    rw [hh]
  have hsum : (P.card:ℝ)*D≤A*∑ p∈P,((G p).card:ℝ) := by
    rw [hEcard,hblock] at hbcard
    dsimp only [A]
    exact_mod_cast hbcard
  let P' := P.filter fun p => (D:ℝ)≤2*A*(G p).card
  have hPsub : P'⊆P := Finset.filter_subset _ _
  have hGcard (p : X) (hp : p∈P) : (G p).card≤D :=
    (Finset.card_filter_le _ _).trans_eq (hF p hp).2
  have hsum' : ∑ p∈P,((G p).card:ℝ)≤(P'.card:ℝ)*D+P.card*(D/(2*A)) := by
    calc
      _ = (∑ p∈P',((G p).card:ℝ)) + ∑ p∈P.filter (fun p => ¬(D:ℝ)≤2*A*(G p).card),((G p).card:ℝ) := by
        symm
        exact Finset.sum_filter_add_sum_filter_not P (fun p => (D:ℝ)≤2*A*(G p).card) _
      _ ≤ (∑ _p∈P',(D:ℝ)) + ∑ _p∈P.filter (fun p => ¬(D:ℝ)≤2*A*(G p).card),D/(2*A) := by
        apply add_le_add
        · exact Finset.sum_le_sum fun p hp => by exact_mod_cast hGcard p (hPsub hp)
        · apply Finset.sum_le_sum
          intro p hp
          exact (le_div_iff₀ (by positivity : 0<2*A)).mpr (by
            rw [mul_comm]
            exact (lt_of_not_ge (Finset.mem_filter.mp hp).2).le)
      _ ≤ _ := by
        simp only [Finset.sum_const,nsmul_eq_mul]
        apply add_le_add_left
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_filter_le P _) (by positivity)
  have hpaid : (P.card:ℝ)≤2*A*P'.card := by
    have hA0 : 0<A := by linarith
    have h := hsum.trans (mul_le_mul_of_nonneg_left hsum' hA0.le)
    have he : A*((P.card:ℝ)*((D:ℝ)/(2*A)))=(P.card:ℝ)*D/2 := by field_simp [hA0.ne']; ring
    rw [mul_add,he] at h
    apply le_of_mul_le_mul_right _ (by exact_mod_cast hD : (0:ℝ)<D)
    calc
      _ ≤ 2*(A*((P'.card:ℝ)*D)) := by linarith
      _ = _ := by ring
  have hP' : P'.Nonempty := by
    apply Finset.card_pos.mp
    by_contra! h
    have he0 : P'.card=0 := Nat.le_zero.mp h
    rw [he0,Nat.cast_zero,mul_zero] at hpaid
    have hpos : 0<(P.card:ℝ) := by exact_mod_cast hP.card_pos
    linarith
  refine ⟨P',G,B,L,hP',hPsub,hL,hpaid,hBsub,hglobal,fun u hu => (hb u hu).2,?_⟩
  intro p hp
  refine ⟨Finset.filter_subset _ _,(Finset.mem_filter.mp hp).2,?_⟩
  intro u hu
  obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hu
  exact (Finset.mem_filter.mp ht).2

end
end Falconer
