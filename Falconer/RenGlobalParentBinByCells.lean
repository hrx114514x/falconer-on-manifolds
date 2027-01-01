import Falconer.RenGlobalParentExactBin

namespace Falconer
noncomputable section
open Classical Finset
variable {X Y Q U : Type*} [DecidableEq X] [DecidableEq Y] [DecidableEq Q] [DecidableEq U]

set_option maxHeartbeats 1000000 in
/-- Choose one global fine tube-parent size class by the number of
coarse point cells that favor it. Unlike selecting solely by total
fine incidence mass, this retains a logarithmic fraction of coarse
cells AND a logarithmic fraction of the original fine points in every
retained coarse cell. -/
theorem ren_global_parent_bin_by_cells
    (P : Finset X) (T : Finset Y) (F : X → Finset Y)
    (parentP : X → Q) (parentT : Y → U) (D : ℕ)
    (hP : P.Nonempty) (hD : 0<D)
    (hF : ∀ p∈P, F p⊆T ∧ (F p).card=D) :
    let J : ℝ := (Nat.log 2 T.card+1:ℕ)
    ∃ (Qs : Finset Q) (P' : Q → Finset X) (G : Q → X → Finset Y)
      (B : Finset U) (L : ℕ),
      Qs.Nonempty ∧ Qs⊆P.image parentP ∧ 0<L ∧
      ((P.image parentP).card:ℝ)≤J*Qs.card ∧ B⊆T.image parentT ∧
      L*B.card≤T.card ∧ (∀ u∈B, (renParentFibre T parentT u).card<2*L) ∧
      (∀ Q₀∈Qs, (P' Q₀).Nonempty ∧ P' Q₀⊆P.filter (fun p => parentP p=Q₀) ∧
        (((P.filter fun p => parentP p=Q₀).card:ℝ))≤2*J*(P' Q₀).card ∧
        ∀ p∈P' Q₀, G Q₀ p⊆F p ∧ (D:ℝ)≤2*J*(G Q₀ p).card ∧ (G Q₀ p).image parentT⊆B) := by
  let Q₀ := P.image parentP
  have hQ₀ : Q₀.Nonempty := hP.image _
  let localP := fun q => P.filter fun p => parentP p=q
  let J : ℝ := (Nat.log 2 T.card+1:ℕ)
  let B := fun j => (T.image parentT).filter fun u => Nat.log 2 (renParentFibre T parentT u).card=j
  have hex (q : Q) : ∃ j : ℕ, ∃ P' : Finset X, ∃ G : X → Finset Y, q∈Q₀ →
      j≤Nat.log 2 T.card ∧ P'.Nonempty ∧ P'⊆localP q ∧ ((localP q).card:ℝ)≤2*J*P'.card ∧
      ∀ p∈P', G p⊆F p ∧ (D:ℝ)≤2*J*(G p).card ∧ (G p).image parentT⊆B j := by
    by_cases hq : q∈Q₀
    · obtain ⟨p,hp,he⟩ := Finset.mem_image.mp hq
      have hloc : (localP q).Nonempty := ⟨p,Finset.mem_filter.mpr ⟨hp,he⟩⟩
      obtain ⟨j,hj,P',G,hP',hsub,hsize,hG⟩ :=
        ren_global_parent_exact_bin (localP q) T F parentT D hloc hD
          (fun p hp => hF p (Finset.mem_filter.mp hp).1)
      exact ⟨j,P',G,fun _ => ⟨hj,hP',hsub,hsize,hG⟩⟩
    · exact ⟨0,∅,fun _=>∅,fun h => (hq h).elim⟩
  choose j P' G hgood using hex
  let Js := Q₀.image j
  let block := fun a => Q₀.filter fun q => j q=a
  obtain ⟨a,ha,hmax⟩ := Finset.exists_max_image Js (fun a => (block a).card) (hQ₀.image _)
  let Qs := block a
  have hQs : Qs.Nonempty := by
    obtain ⟨q,hq,hj⟩ := Finset.mem_image.mp ha
    exact ⟨q,Finset.mem_filter.mpr ⟨hq,hj⟩⟩
  have hQsub : Qs⊆Q₀ := Finset.filter_subset _ _
  have hJs : Js⊆Finset.range (Nat.log 2 T.card+1) := by
    intro j' hj'
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hj'
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (hgood q hq).1)
  have hQsize : Q₀.card≤(Nat.log 2 T.card+1)*Qs.card := by
    calc
      _ = ∑ j'∈Js,(block j').card := Finset.card_eq_sum_card_image j Q₀
      _ ≤ ∑ _j'∈Js,Qs.card := Finset.sum_le_sum hmax
      _ = Js.card*Qs.card := by simp [Nat.mul_comm]
      _ ≤ _ := Nat.mul_le_mul_right _ (by simpa using Finset.card_le_card hJs)
  let L := 2^a
  have hL : 0<L := by dsimp [L]; positivity
  have hBsub : B a⊆T.image parentT := Finset.filter_subset _ _
  have hb (u : U) (hu : u∈B a) :
      L≤(renParentFibre T parentT u).card ∧ (renParentFibre T parentT u).card<2*L := by
    obtain ⟨hU,hj'⟩ := Finset.mem_filter.mp hu
    obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hU
    have hnon : (renParentFibre T parentT (parentT t)).Nonempty := ⟨t,Finset.mem_filter.mpr ⟨ht,rfl⟩⟩
    have hlo := Nat.pow_log_le_self 2 hnon.card_pos.ne'
    have hhi := Nat.lt_pow_succ_log_self (by norm_num : 1<2) (renParentFibre T parentT (parentT t)).card
    rw [hj'] at hlo hhi
    exact ⟨hlo,by simpa [L,pow_succ,mul_comm] using hhi⟩
  have hglobal : L*(B a).card≤T.card := by
    calc
      _ = ∑ _u∈B a,L := by simp [Nat.mul_comm]
      _ ≤ ∑ u∈B a,(renParentFibre T parentT u).card := Finset.sum_le_sum fun u hu => (hb u hu).1
      _ ≤ ∑ u∈T.image parentT,(renParentFibre T parentT u).card :=
        Finset.sum_le_sum_of_subset_of_nonneg hBsub (fun _ _ _ => Nat.zero_le _)
      _ = _ := (Finset.card_eq_sum_card_image parentT T).symm
  refine ⟨Qs,P',G,B a,L,hQs,hQsub,hL,by exact_mod_cast hQsize,hBsub,hglobal,fun u hu => (hb u hu).2,?_⟩
  intro q hq
  obtain ⟨hq₀,hja⟩ := Finset.mem_filter.mp hq
  have hh := hgood q hq₀
  refine ⟨hh.2.1,hh.2.2.1,hh.2.2.2.1,?_⟩
  intro p hp
  have hg := hh.2.2.2.2 p hp
  rw [hja] at hg
  exact hg

end
end Falconer
