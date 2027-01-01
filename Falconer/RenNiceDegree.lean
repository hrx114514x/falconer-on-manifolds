import Falconer.RenBushSelection
import Mathlib.Data.Nat.Log

/-! Actual dyadic local-degree selection for a nice configuration in
Ren's Proposition 2.13. The original local families, point support,
and incidence relation are only restricted. No new edge is created. -/
namespace Falconer
noncomputable section
open Set Finset
variable {X Y : Type*} [DecidableEq X] [DecidableEq Y]

/-- Select one true dyadic degree class and thin every local fibre
to exactly M (a power of two). At most a log-sized point loss and
a factor two local nonconcentration loss occur. -/
theorem ren_nice_dyadic_degree (P : Finset X) (T : Finset Y)
    (F : X → Finset Y) (hP : P.Nonempty)
    (hF : ∀ p∈P, (F p).Nonempty ∧ F p⊆T) :
    ∃ (P' : Finset X) (F' : X → Finset Y) (M : ℕ),
      P'.Nonempty ∧ P'⊆P ∧ 0<M ∧
      P.card ≤ (Nat.log 2 T.card+1)*P'.card ∧
      (∀ p∈P', F' p⊆F p ∧ (F' p).card=M ∧ (F p).card<2*M) ∧
      (P'.biUnion F')⊆T ∧
      (∀ p∈P', F' p⊆P'.biUnion F') := by
  classical
  let bin : X → ℕ := fun p => Nat.log 2 (F p).card
  let B := P.image bin
  let fiber := fun b => P.filter fun p => bin p=b
  have hB : B.Nonempty := hP.image _
  obtain ⟨b,hb,hmax⟩ := Finset.exists_max_image B (fun b => (fiber b).card) hB
  let P' := fiber b
  let M := 2^b
  have hP' : P'.Nonempty := by
    obtain ⟨p,hp,hbin⟩ := Finset.mem_image.mp hb
    exact ⟨p,Finset.mem_filter.mpr ⟨hp,hbin⟩⟩
  have hsub : P'⊆P := Finset.filter_subset _ _
  have hM : 0<M := by dsimp [M]; positivity
  have hFdeg (p : X) (hp : p∈P') : M≤(F p).card ∧ (F p).card<2*M := by
    have hb' := (Finset.mem_filter.mp hp).2
    have hnon := (hF p (hsub hp)).1.card_pos.ne'
    have hlow := Nat.pow_log_le_self 2 hnon
    have hhi := Nat.lt_pow_succ_log_self (by norm_num : 1<2) (F p).card
    dsimp [bin] at hb'
    rw [hb'] at hlow hhi
    exact ⟨hlow,by simpa [M,pow_succ,mul_comm] using hhi⟩
  have hbinSub : B⊆Finset.range (Nat.log 2 T.card+1) := by
    intro k hk
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hk
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le
      (Nat.log_mono_right (Finset.card_le_card (hF p hp).2)))
  have hcard : P.card ≤ (Nat.log 2 T.card+1)*P'.card := by
    calc
      _ = ∑ b∈B,(fiber b).card := Finset.card_eq_sum_card_image bin P
      _ ≤ ∑ _b∈B,P'.card := Finset.sum_le_sum hmax
      _ = B.card*P'.card := by simp [Nat.mul_comm]
      _ ≤ _ := Nat.mul_le_mul_right _ (by simpa using Finset.card_le_card hbinSub)
  have hex (p : X) : ∃ F' : Finset Y, p∈P' → F'⊆F p ∧ F'.card=M := by
    by_cases hp : p∈P'
    · obtain ⟨S,hS,hScard⟩ := Finset.exists_subset_card_eq (hFdeg p hp).1
      exact ⟨S,fun _ => ⟨hS,hScard⟩⟩
    · exact ⟨∅,fun h => (hp h).elim⟩
  choose F' hF' using hex
  refine ⟨P',F',M,hP',hsub,hM,hcard,fun p hp => ⟨(hF' p hp).1,(hF' p hp).2,(hFdeg p hp).2⟩,?_,?_⟩
  · intro t ht
    obtain ⟨p,hp,ht⟩ := Finset.mem_biUnion.mp ht
    exact (hF p (hsub hp)).2 ((hF' p hp).1 ht)
  · exact fun p hp t ht => Finset.mem_biUnion.mpr ⟨p,hp,ht⟩

/-- Exact preservation of arbitrary finite geometric tests after
the dyadic equal-degree selection. This one result applies separately
to point balls, tube caps, and tube plane bands, with the same F'. -/
theorem ren_nice_relative_transfer (P P' : Finset X) (F F' : X → Finset Y)
    (hPsub : P'⊆P) (L C : ℝ) (hL : 0≤L) (hC : 0≤C)
    (hPsize : (P.card:ℝ)≤L*(P'.card:ℝ))
    (M : ℕ) (hF : ∀ p∈P', F' p⊆F p ∧ (F' p).card=M ∧ (F p).card<2*M)
    (B : X → Prop) [DecidablePred B] (U : Y → Prop) [DecidablePred U]
    (hpoint : ((P.filter B).card:ℝ)≤C*P.card)
    (htube : ∀ p∈P, (((F p).filter U).card:ℝ)≤C*(F p).card) :
    (((P'.filter B).card:ℝ)≤(C*L)*P'.card) ∧
    ∀ p∈P', (((F' p).filter U).card:ℝ)≤(2*C)*(F' p).card := by
  classical
  constructor
  · calc
      _ ≤ ((P.filter B).card:ℝ) := by exact_mod_cast Finset.card_le_card (Finset.filter_subset_filter _ hPsub)
      _ ≤ _ := hpoint
      _ ≤ C*(L*P'.card) := mul_le_mul_of_nonneg_left hPsize hC
      _ = _ := by ring
  · intro p hp
    obtain ⟨hsub,hM,hdeg⟩ := hF p hp
    calc
      _ ≤ (((F p).filter U).card:ℝ) := by exact_mod_cast Finset.card_le_card (Finset.filter_subset_filter _ hsub)
      _ ≤ C*(F p).card := htube p (hPsub hp)
      _ ≤ C*(2*(M:ℝ)) := mul_le_mul_of_nonneg_left (by exact_mod_cast hdeg.le) hC
      _ = _ := by rw [hM]; ring

end
end Falconer
