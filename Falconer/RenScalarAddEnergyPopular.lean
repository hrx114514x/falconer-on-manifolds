import Falconer.RenBSGFinite

namespace Falconer
noncomputable section
open Finset
open scoped BigOperators
open Classical
set_option maxHeartbeats 2000000
variable {G : Type*} [AddCommGroup G] [DecidableEq G]

def renAddRep (A B : Finset G) (z : G) :=
  ((A.product B).filter (fun p=>p.1+p.2=z)).card

def renAddLabels (A B : Finset G) :=
  (A.product B).image (fun p=>p.1+p.2)

def renAddEnergy (A B : Finset G) : ℝ :=
  ∑ z∈renAddLabels A B,(renAddRep A B z:ℝ)^2

theorem renAddRep_sum (A B : Finset G) :
    ∑ z∈renAddLabels A B,(renAddRep A B z:ℝ) = (A.card:ℝ)*B.card := by
  exact_mod_cast (by
    simpa [renAddLabels,renAddRep,Finset.card_product] using
      (Finset.card_eq_sum_card_image (fun p : G×G=>p.1+p.2) (A.product B)).symm :
      ∑ z∈renAddLabels A B,renAddRep A B z=A.card*B.card)

theorem renAddRep_le_left (A B : Finset G) (z : G) :
    renAddRep A B z ≤ A.card := by
  unfold renAddRep
  apply Finset.card_le_card_of_injOn (fun p : G×G=>p.1)
  · intro p hp
    exact (mem_product.mp (mem_filter.mp hp).1).1
  · intro p hp q hq he
    have hp' := (mem_filter.mp hp).2
    have hq' := (mem_filter.mp hq).2
    change p.1=q.1 at he
    exact Prod.ext he (by rw [he] at hp'; exact add_left_cancel (hp'.trans hq'.symm))

theorem renAddRep_le_right (A B : Finset G) (z : G) :
    renAddRep A B z ≤ B.card := by
  unfold renAddRep
  apply Finset.card_le_card_of_injOn (fun p : G×G=>p.2)
  · intro p hp
    exact (mem_product.mp (mem_filter.mp hp).1).2
  · intro p hp q hq he
    have hp' := (mem_filter.mp hp).2
    have hq' := (mem_filter.mp hq).2
    change p.2=q.2 at he
    exact Prod.ext (by rw [he] at hp'; exact add_right_cancel (hp'.trans hq'.symm)) he

/-- The actual popular sum labels from a finite additive energy
bound. Both endpoint sets and every edge remain original. -/
theorem renAddEnergy_popular (A B : Finset G) {K : ℝ} (hK : 1≤K)
    (ha : A.Nonempty) (hb : B.Nonempty)
    (hE : ((A.card:ℝ)*B.card)^(3/2:ℝ)/K≤renAddEnergy A B) :
    ∃ P : Finset G,
      ((A.card:ℝ)*B.card)/(2*K) ≤
        (bsgEdges A B (fun a b=>a+b∈P)).card ∧
      (P.card:ℝ) ≤ 2*K*Real.sqrt ((A.card:ℝ)*B.card) := by
  let M := (A.card:ℝ)*B.card
  let S := Real.sqrt M
  have hM : 0<M := mul_pos (by exact_mod_cast ha.card_pos) (by exact_mod_cast hb.card_pos)
  have hS : 0<S := Real.sqrt_pos.2 hM
  have hSsq : S^2=M := Real.sq_sqrt hM.le
  have hK0 : 0<K := by linarith
  have he : M^(3/2:ℝ)=M*S := by
    -- exponent 3/2 = 1+1/2
    rw [show (3/2:ℝ)=1+1/2 by norm_num,Real.rpow_add hM,Real.rpow_one,←Real.sqrt_eq_rpow]
  change M^(3/2:ℝ)/K≤_ at hE
  rw [he] at hE
  let t := S/(2*K)
  have ht : 0<t := by positivity
  let P := (renAddLabels A B).filter fun z=>t≤(renAddRep A B z:ℝ)
  have hP : P⊆renAddLabels A B := Finset.filter_subset _ _
  have hPcard : (P.card:ℝ)≤2*K*S := by
    have H : (P.card:ℝ)*t≤∑z∈P,(renAddRep A B z:ℝ) := by
      calc
        _ = ∑ z∈P,t := by simp [nsmul_eq_mul]
        _ ≤ _ := Finset.sum_le_sum fun z hz=>(mem_filter.mp hz).2
    have HH := H.trans ((Finset.sum_le_sum_of_subset_of_nonneg hP (fun z _ _=>Nat.cast_nonneg _)).trans_eq (renAddRep_sum A B))
    dsimp [t] at HH
    apply (le_of_mul_le_mul_right _ hS)
    rw [←mul_div_assoc] at HH
    have HH' := (div_le_iff₀ (show 0<2*K by positivity)).mp HH
    change (P.card:ℝ)*S≤M*(2*K) at HH'
    rw [←hSsq] at HH'
    nlinarith
  have hR (z : G) : (renAddRep A B z:ℝ)≤S := by
    have h₁ : (renAddRep A B z:ℝ)≤A.card := by exact_mod_cast renAddRep_le_left A B z
    have h₂ : (renAddRep A B z:ℝ)≤B.card := by exact_mod_cast renAddRep_le_right A B z
    apply (le_of_sq_le_sq _ hS.le)
    rw [hSsq,pow_two]
    exact mul_le_mul h₁ h₂ (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hEbound : renAddEnergy A B ≤
      S*(∑z∈P,(renAddRep A B z:ℝ))+t*M := by
    unfold renAddEnergy
    rw [←Finset.sum_filter_add_sum_filter_not (s:=renAddLabels A B) (p:=fun z=>t≤(renAddRep A B z:ℝ))]
    apply add_le_add
    · rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro z _
      rw [pow_two]
      exact mul_le_mul_of_nonneg_right (hR z) (Nat.cast_nonneg _)
    · calc
        _ ≤ ∑z∈(renAddLabels A B).filter (fun z=>¬ t≤(renAddRep A B z:ℝ)),t*(renAddRep A B z:ℝ) := by
          apply Finset.sum_le_sum
          intro z hz
          rw [pow_two]
          exact mul_le_mul_of_nonneg_right (le_of_lt (lt_of_not_ge (mem_filter.mp hz).2)) (Nat.cast_nonneg _)
        _ ≤ t*M := by
          rw [←Finset.mul_sum]
          exact mul_le_mul_of_nonneg_left ((Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun z _ _=>Nat.cast_nonneg _)).trans_eq (renAddRep_sum A B)) ht.le
  have hpop : M/(2*K) ≤ ∑z∈P,(renAddRep A B z:ℝ) := by
    have H := hE.trans hEbound
    have Ht : t*M=M*S/(2*K) := by dsimp [t]; ring
    rw [Ht] at H
    apply le_of_mul_le_mul_left _ hS
    have H' : M*S/K=2*(M*S/(2*K)) := by field_simp [hK0.ne']; ring
    rw [H'] at H
    rw [show S*(M/(2*K))=M*S/(2*K) by ring]
    linarith
  have hcount : ((bsgEdges A B (fun a b=>a+b∈P)).card:ℝ) = ∑z∈P,(renAddRep A B z:ℝ) := by
    let E := bsgEdges A B (fun a b=>a+b∈P)
    have hi : E.image (fun p=>p.1+p.2)=P := by
      ext z
      constructor
      · rintro hz
        obtain ⟨p,hp,rfl⟩ := mem_image.mp hz
        exact (mem_filter.mp hp).2
      · intro hz
        obtain ⟨p,hp,rfl⟩ := mem_image.mp (hP hz)
        exact mem_image.mpr ⟨p,mem_filter.mpr ⟨hp,hz⟩,rfl⟩
    have hf (z : G) (hz : z∈P) : (E.filter (fun p=>p.1+p.2=z)).card=renAddRep A B z := by
      unfold renAddRep
      congr 1
      ext p
      constructor
      · intro hp
        obtain ⟨hpE,he⟩:=mem_filter.mp hp
        exact mem_filter.mpr ⟨(mem_filter.mp hpE).1,he⟩
      · intro hp
        obtain ⟨hpAB,he⟩:=mem_filter.mp hp
        have hPz : p.1+p.2∈P := by rw [he]; exact hz
        exact mem_filter.mpr ⟨mem_filter.mpr ⟨hpAB,hPz⟩,he⟩
    change (E.card:ℝ)=_
    rw [Finset.card_eq_sum_card_image (fun p=>p.1+p.2) E,Nat.cast_sum,hi]
    exact Finset.sum_congr rfl (fun z hz=>by exact_mod_cast hf z hz)
  exact ⟨P,by rw [hcount]; exact hpop,hPcard⟩

/-- High exact additive energy gives BSG-ready dense original graph,
then an actual small full sumset, independently of any scalar
sum-product growth theorem. -/
theorem renAddEnergy_BSG (A B : Finset G) {K : ℝ} (hK : 1≤K)
    (ha : A.Nonempty) (hb : B.Nonempty)
    (hE : ((A.card:ℝ)*B.card)^(3/2:ℝ)/K≤renAddEnergy A B) :
    ∃ A'⊆A, ∃ B'⊆B,
      (A.card:ℝ)/(16*(2*K)^2)≤A'.card ∧
      (B.card:ℝ)/(16*(2*K)^2)≤B'.card ∧
      (((A'.product B').image fun p=>p.1+p.2).card:ℝ)≤
        4096*(2*K)^8*Real.sqrt ((A.card:ℝ)*B.card) := by
  obtain ⟨P,hPedge,hPcard⟩ := renAddEnergy_popular A B hK ha hb hE
  have hsub : renBSGRestrictedSums A B (fun a b=>a+b∈P) ⊆ P := by
    intro z hz
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hz
    exact (mem_filter.mp hp).2
  have hsmall : (renBSGRestrictedSums A B (fun a b=>a+b∈P)).card ≤
      2*K*Real.sqrt ((A.card:ℝ)*B.card) :=
    (show (↑(renBSGRestrictedSums A B (fun a b=>a+b∈P)).card:ℝ)≤P.card by exact_mod_cast card_le_card hsub).trans hPcard
  obtain ⟨A',ha',B',hb',hA,hB,hS,_⟩ := renBSG_finite A B (fun a b=>a+b∈P) (K:=2*K) (by linarith) hPedge hsmall
  exact ⟨A',ha',B',hb',hA,hB,hS⟩

end
end Falconer
