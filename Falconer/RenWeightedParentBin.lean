import Falconer.RenNiceDegree

/-! Weighted parent-degree bin used in Ren's two-scale decomposition:
each point retains a large portion of its actual fine incident tubes,
and coarse families are exact parent images with comparable fiber
sizes. This is stronger than a bucket on coarse degrees alone. -/
namespace Falconer
noncomputable section
open Classical Finset
variable {X Y : Type*} [DecidableEq X] [DecidableEq Y]

def renParentFibre (F : Finset X) (π : X → Y) (u : Y) : Finset X :=
  F.filter fun t => π t=u

/-- Select a large weighted block of original fine tubes according to
the powers-of-two sizes of their exact parent fibers. -/
theorem ren_weighted_parent_bin (F : Finset X) (π : X → Y) (hF : F.Nonempty) :
    ∃ (G : Finset X) (L : ℕ),
      G.Nonempty ∧ G⊆F ∧ 0<L ∧
      F.card≤(Nat.log 2 F.card+1)*G.card ∧
      (∀ u∈G.image π, L≤(renParentFibre G π u).card ∧
        (renParentFibre G π u).card<2*L ∧
        renParentFibre G π u=renParentFibre F π u) := by
  let bin : X → ℕ := fun t => Nat.log 2 (renParentFibre F π (π t)).card
  let B := F.image bin
  let block := fun b => F.filter fun t => bin t=b
  obtain ⟨b,hb,hmax⟩ := Finset.exists_max_image B (fun b => (block b).card) (hF.image _)
  let G := block b
  have hG : G.Nonempty := by
    obtain ⟨t,ht,hbin⟩ := Finset.mem_image.mp hb
    exact ⟨t,Finset.mem_filter.mpr ⟨ht,hbin⟩⟩
  have hsub : G⊆F := Finset.filter_subset _ _
  let L := 2^b
  have hL : 0<L := by dsimp [L]; positivity
  have hbsub : B⊆Finset.range (Nat.log 2 F.card+1) := by
    intro k hk
    obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hk
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.log_mono_right
      (Finset.card_filter_le _ _)))
  have hcard : F.card≤(Nat.log 2 F.card+1)*G.card := by
    calc
      _ = ∑ k∈B, (block k).card := Finset.card_eq_sum_card_image bin F
      _ ≤ ∑ _k∈B,G.card := Finset.sum_le_sum hmax
      _ = B.card*G.card := by simp [Nat.mul_comm]
      _ ≤ _ := Nat.mul_le_mul_right _ (by simpa using Finset.card_le_card hbsub)
  refine ⟨G,L,hG,hsub,hL,hcard,?_⟩
  intro u hu
  obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hu
  have hb' := (Finset.mem_filter.mp ht).2
  have hnon : (renParentFibre F π (π t)).Nonempty :=
    ⟨t,Finset.mem_filter.mpr ⟨hsub ht,rfl⟩⟩
  have hsame : renParentFibre G π (π t)=renParentFibre F π (π t) := by
    ext s
    constructor
    · intro hs
      exact Finset.mem_filter.mpr ⟨hsub (Finset.mem_filter.mp hs).1,(Finset.mem_filter.mp hs).2⟩
    · intro hs
      obtain ⟨hsF,he⟩ := Finset.mem_filter.mp hs
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hsF,?_⟩,he⟩
      change Nat.log 2 (renParentFibre F π (π s)).card=b
      rw [he]
      exact hb'
  rw [hsame]
  have hlo := Nat.pow_log_le_self 2 hnon.card_pos.ne'
  have hhi := Nat.lt_pow_succ_log_self (by norm_num : 1<2) (renParentFibre F π (π t)).card
  change Nat.log 2 (renParentFibre F π (π t)).card=b at hb'
  rw [hb'] at hlo hhi
  exact ⟨hlo,by simpa [L,pow_succ,mul_comm] using hhi,rfl⟩

/-- Exact lower count for a coarse subset, charging its distinct
parents to disjoint actual fine fibers. -/
theorem ren_parent_test_charge (G : Finset X) (π : X → Y) (L : ℕ)
    (hL : ∀ u∈G.image π, L≤(renParentFibre G π u).card)
    (U : Y → Prop) [DecidablePred U] :
    L*((G.image π).filter U).card≤(G.filter fun t => U (π t)).card := by
  let H := G.filter fun t => U (π t)
  have himage : H.image π = (G.image π).filter U := by
    ext u
    simp only [H,Finset.mem_image,Finset.mem_filter]
    constructor
    · rintro ⟨t,⟨ht,hu⟩,rfl⟩
      exact ⟨⟨t,ht,rfl⟩,hu⟩
    · rintro ⟨⟨t,ht,rfl⟩,hu⟩
      exact ⟨t,⟨ht,hu⟩,rfl⟩
  rw [←himage,Finset.card_eq_sum_card_image π H]
  calc
    _ = ∑ _u∈H.image π,L := by simp [Nat.mul_comm]
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro u hu
      have hu' := Finset.mem_filter.mp (himage ▸ hu)
      have he : H.filter (fun t => π t=u)=renParentFibre G π u := by
        ext t
        simp only [H,renParentFibre,Finset.mem_filter]
        constructor
        · rintro ⟨⟨ht,_⟩,he⟩
          exact ⟨ht,he⟩
        · rintro ⟨ht,rfl⟩
          exact ⟨⟨ht,hu'.2⟩,rfl⟩
      rw [he]
      exact hL u hu'.1

/-- Coarse test upper bounds after the weighted parent selection.
Any actual fine geometric enlarged test containing the full pullback
of the coarse test is paid by the same original fine count. -/
theorem ren_parent_relative_transfer
    (F G : Finset X) (π : X → Y) (L : ℕ)
    (hsub : G⊆F) (hL : 0<L)
    (hsize : F.card≤(Nat.log 2 F.card+1)*G.card)
    (hbin : ∀ u∈G.image π, L≤(renParentFibre G π u).card ∧
        (renParentFibre G π u).card<2*L)
    (U : Y → Prop) [DecidablePred U] (V : X → Prop) [DecidablePred V]
    (hPull : ∀ t∈G, U (π t) → V t)
    (K : ℝ) (hK : 0≤K)
    (hcount : ((F.filter V).card:ℝ)≤K*F.card) :
    (((G.image π).filter U).card:ℝ)≤
      (2*(Nat.log 2 F.card+1:ℕ)*K)*(G.image π).card := by
  have hcharge := ren_parent_test_charge G π L (fun u hu => (hbin u hu).1) U
  have hbound : G.card≤2*L*(G.image π).card := by
    calc
      _ = ∑ u∈G.image π,(renParentFibre G π u).card := Finset.card_eq_sum_card_image π G
      _ ≤ ∑ _u∈G.image π,2*L := Finset.sum_le_sum fun u hu => (hbin u hu).2.le
      _ = _ := by simp [Nat.mul_comm]
  have hsub' : G.filter (fun t => U (π t)) ⊆ F.filter V := by
    intro t ht
    obtain ⟨htG,htU⟩ := Finset.mem_filter.mp ht
    exact Finset.mem_filter.mpr ⟨hsub htG,hPull t htG htU⟩
  have hh : (L:ℝ)*((G.image π).filter U).card≤
      (2*(Nat.log 2 F.card+1:ℕ)*K)*(G.image π).card*L := by
    calc
      _ ≤ ((G.filter fun t => U (π t)).card:ℝ) := by exact_mod_cast hcharge
      _ ≤ ((F.filter V).card:ℝ) := by exact_mod_cast Finset.card_le_card hsub'
      _ ≤ _ := hcount
      _ ≤ K*((Nat.log 2 F.card+1:ℕ)*G.card) := by exact mul_le_mul_of_nonneg_left (by exact_mod_cast hsize) hK
      _ ≤ K*((Nat.log 2 F.card+1:ℕ)*(2*(L:ℝ)*(G.image π).card)) := by
        gcongr
        exact_mod_cast hbound
      _ = _ := by ring
  exact le_of_mul_le_mul_left (by simpa [mul_comm,mul_left_comm,mul_assoc] using hh) (by exact_mod_cast hL : (0:ℝ)<L)

end
end Falconer
