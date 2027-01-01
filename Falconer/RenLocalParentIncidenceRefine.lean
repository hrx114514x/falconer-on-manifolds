import Falconer.RenWeightedParentBin

namespace Falconer
noncomputable section
open Classical Finset
variable {X Y U : Type*} [DecidableEq X] [DecidableEq Y] [DecidableEq U]

def renParentEdges (P : Finset X) (T : Finset Y) (F : X → Finset Y) : Finset (X×Y) :=
  (P ×ˢ T).filter fun z => z.2∈F z.1

theorem renParentEdges_card (P : Finset X) (T : Finset Y) (F : X → Finset Y)
    (hF : ∀ p∈P, F p⊆T) :
    (renParentEdges P T F).card=∑ p∈P,(F p).card := by
  simp only [renParentEdges,Finset.card_eq_sum_ones,Finset.sum_filter,Finset.sum_product]
  apply Finset.sum_congr rfl
  intro p hp
  rw [←Finset.sum_filter]
  have hh : T.filter (fun t => t∈F p)=F p := by
    ext t
    simp only [Finset.mem_filter]
    exact ⟨And.right,fun ht => ⟨hF p hp ht,ht⟩⟩
  rw [hh]

set_option maxHeartbeats 800000 in
/-- Exact two-level local tube-parent refinement. Weighted parent
selection is performed on the actual edge set, retaining original
fine incidence mass. All coarse tests whose parent pullbacks lie in
an original edge test inherit the normalized mass estimate. -/
theorem ren_local_parent_incidence_refine
    (P : Finset X) (T : Finset Y) (F : X → Finset Y) (π : Y → U)
    (hP : P.Nonempty) (Dmin Dmax : ℝ) (hmin : 0<Dmin) (hmm : Dmin≤Dmax)
    (hF : ∀ p∈P, F p⊆T ∧ Dmin≤(F p).card ∧ ((F p).card:ℝ)≤Dmax) :
    let E := renParentEdges P T F
    let J : ℝ := (Nat.log 2 E.card+1:ℕ)
    ∃ (P' : Finset X) (G : X → Finset Y) (B : Finset U),
      P'.Nonempty ∧ P'⊆P ∧ B.Nonempty ∧ B⊆T.image π ∧
      ((P.card:ℝ)*Dmin≤2*J*Dmax*P'.card) ∧
      (∀ p∈P', G p⊆F p ∧ Dmin≤2*J*(G p).card ∧ (G p).image π⊆B) ∧
      (∀ (V : U → Prop) [DecidablePred V] (H : X×Y → Prop) [DecidablePred H] (K : ℝ), 0≤K →
        (∀ z∈E, V (π z.2) → H z) →
        ((E.filter H).card:ℝ)≤K*E.card →
        (((B.filter V).card:ℝ))≤(2*J*K)*B.card) := by
  dsimp only
  let E := renParentEdges P T F
  let J : ℝ := (Nat.log 2 E.card+1:ℕ)
  let parent := fun z : X×Y => π z.2
  have hDmax : 0<Dmax := hmin.trans_le hmm
  obtain ⟨p,hp⟩ := hP
  have hfp : (F p).Nonempty := Finset.card_pos.mp (by
    exact_mod_cast hmin.trans_le (hF p hp).2.1)
  obtain ⟨t,ht⟩ := hfp
  have hE : E.Nonempty := ⟨(p,t),Finset.mem_filter.mpr
    ⟨Finset.mem_product.mpr ⟨hp,(hF p hp).1 ht⟩,ht⟩⟩
  obtain ⟨S,L,hS,hsub,hL,hsize,hbin⟩ := ren_weighted_parent_bin E parent hE
  let B := S.image parent
  let G := fun p => (F p).filter fun t => π t∈B
  have hB : B.Nonempty := hS.image _
  have hBS : B⊆T.image π := by
    intro u hu
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hu
    exact Finset.mem_image.mpr ⟨z.2,(Finset.mem_product.mp (Finset.mem_filter.mp (hsub hz)).1).2,rfl⟩
  have hSfull : S=renParentEdges P T G := by
    ext z
    constructor
    · intro hz
      obtain ⟨hzE,hzF⟩ := Finset.mem_filter.mp (hsub hz)
      exact Finset.mem_filter.mpr ⟨hzE,Finset.mem_filter.mpr ⟨hzF,Finset.mem_image.mpr ⟨z,hz,rfl⟩⟩⟩
    · intro hz
      obtain ⟨hzPT,hzF⟩ := Finset.mem_filter.mp hz
      obtain ⟨hzF,hzB⟩ := Finset.mem_filter.mp hzF
      have hzE : z∈E := Finset.mem_filter.mpr ⟨hzPT,hzF⟩
      have hfib : z∈renParentFibre E parent (parent z) := Finset.mem_filter.mpr ⟨hzE,rfl⟩
      rw [←(hbin (parent z) hzB).2.2] at hfib
      exact (Finset.mem_filter.mp hfib).1
  have hcount : E.card=∑ p∈P,(F p).card := renParentEdges_card P T F (fun p hp => (hF p hp).1)
  have hSct : S.card=∑ p∈P,(G p).card := by
    rw [hSfull,renParentEdges_card P T G (fun p hp => (Finset.filter_subset _ _).trans (hF p hp).1)]
  have hElo : (P.card:ℝ)*Dmin≤E.card := by
    calc
      _ = ∑ _p∈P,Dmin := by simp
      _ ≤ ∑ p∈P,((F p).card:ℝ) := Finset.sum_le_sum fun p hp => (hF p hp).2.1
      _ = _ := by exact_mod_cast hcount.symm
  have hJ : 1≤J := by dsimp only [J]; push_cast; linarith [show 0≤(Nat.log 2 E.card:ℝ) by positivity]
  have hsum : (P.card:ℝ)*Dmin≤J*∑ p∈P,((G p).card:ℝ) := by
    apply hElo.trans
    dsimp only [J]
    rw [hSct] at hsize
    exact_mod_cast hsize
  let P' := P.filter fun p => Dmin≤2*J*(G p).card
  have hPsub : P'⊆P := Finset.filter_subset _ _
  have hGcard (p : X) (hp : p∈P) : ((G p).card:ℝ)≤Dmax := by
    exact (by exact_mod_cast Finset.card_filter_le (F p) (fun t=>π t∈B) : ((G p).card:ℝ)≤(F p).card).trans (hF p hp).2.2
  have hsum' : ∑ p∈P,((G p).card:ℝ)≤(P'.card:ℝ)*Dmax+P.card*(Dmin/(2*J)) := by
    calc
      _ = (∑ p∈P',((G p).card:ℝ)) + ∑ p∈P.filter (fun p => ¬Dmin≤2*J*(G p).card),((G p).card:ℝ) := by
        symm
        exact Finset.sum_filter_add_sum_filter_not P (fun p => Dmin≤2*J*(G p).card) _
      _ ≤ (∑ _p∈P',Dmax) + ∑ _p∈P.filter (fun p => ¬Dmin≤2*J*(G p).card),Dmin/(2*J) := by
        apply add_le_add
        · exact Finset.sum_le_sum fun p hp => hGcard p (hPsub hp)
        · apply Finset.sum_le_sum
          intro p hp
          exact (le_div_iff₀ (by positivity : 0<2*J)).mpr (by
            rw [mul_comm]
            exact (lt_of_not_ge (Finset.mem_filter.mp hp).2).le)
      _ ≤ _ := by
        simp only [Finset.sum_const,nsmul_eq_mul]
        apply add_le_add_left
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_filter_le P _) (by positivity)
  have hpaid : (P.card:ℝ)*Dmin≤2*J*Dmax*P'.card := by
    have hJ0 : 0<J := by linarith
    have h := hsum.trans (mul_le_mul_of_nonneg_left hsum' hJ0.le)
    have he : J*((P.card:ℝ)*(Dmin/(2*J)))=(P.card:ℝ)*Dmin/2 := by field_simp [hJ0.ne']; ring
    rw [mul_add,he] at h
    calc
      _ ≤ 2*(J*((P'.card:ℝ)*Dmax)) := by linarith
      _ = _ := by ring
  have hP' : P'.Nonempty := by
    apply Finset.card_pos.mp
    by_contra! h
    rw [Nat.le_zero.mp h,Nat.cast_zero,mul_zero] at hpaid
    exact (not_lt_of_ge hpaid) (mul_pos (by exact_mod_cast Finset.card_pos.mpr ⟨p,hp⟩) hmin)
  refine ⟨P',G,B,hP',hPsub,hB,hBS,hpaid,?_,?_⟩
  · intro p hp
    refine ⟨Finset.filter_subset _ _,(Finset.mem_filter.mp hp).2,?_⟩
    intro u hu
    obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hu
    exact (Finset.mem_filter.mp ht).2
  · intro V instV H instH K hK hpull hct
    exact ren_parent_relative_transfer E S parent L hsub hL hsize
      (fun u hu => ⟨(hbin u hu).1,(hbin u hu).2.1⟩)
      V H (fun z hz => hpull z (hsub hz)) K hK hct

end
end Falconer
