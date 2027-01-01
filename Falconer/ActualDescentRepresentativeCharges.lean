import Falconer.DescentStepCounts
import Falconer.SameLawMaskFamily

open Set
open scoped BigOperators
namespace Falconer
noncomputable section

/-- The actual fixed block representatives for the given profile. -/
def actualDescentRepresentatives (A : ℕ→ℝ) (q N : ℕ) : Finset ℕ := by
  classical
  exact (Finset.range (N+1)).filter (IsBlockRepresentative A q N)

theorem actualDescentRepresentatives_mem (A : ℕ→ℝ) (q N p : ℕ) :
    p∈actualDescentRepresentatives A q N ↔ p≤N ∧ IsBlockRepresentative A q N p := by
  classical
  simp [actualDescentRepresentatives,Nat.lt_succ_iff]

theorem actualDescentRepresentatives_card (A : ℕ→ℝ) {q N : ℕ} (hq : 0<q) :
    (actualDescentRepresentatives A q N).card≤N/q+1 := by
  classical
  have H := Finset.card_le_card_of_injOn (fun p : ℕ => p/q)
    (s:=actualDescentRepresentatives A q N) (t:=Finset.range (N/q+1)) ?_ ?_
  · simpa using H
  · intro p hp
    have hpN := (actualDescentRepresentatives_mem A q N p).mp hp |>.1
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (by omega : p≤N)))
  · intro p hp r hr he
    have hp' := ((actualDescentRepresentatives_mem A q N p).mp hp).2
    have hr' := ((actualDescentRepresentatives_mem A q N r).mp hr).2
    exact block_representative_unique hp' hr' (by simp [selectingBlockStart,he])

/-- Every actual listed descriptor anchor is one of the fixed original
representatives. -/
theorem actualDescent_descriptor_representative
    (A : ℕ→ℝ) {q N a t : ℕ} (hq : 0<q)
    (desc : MaskDescriptor) (hd : desc∈listedMaskDescriptors A q N a t) :
    desc.1∈actualDescentRepresentatives A q N := by
  obtain ⟨b,u,hb,hu,ho,_⟩ := (mem_listedMaskDescriptors_iff A q N a t desc).mp hd
  have H := descriptor_origin_span hq ho.1
  have hN := ho.1.2.1
  exact (actualDescentRepresentatives_mem A q N desc.1).2 ⟨by omega,
    selected_is_block_representative ho.2⟩

/-- A charge lying strictly above the parent start and at or below
the next start cannot repeat on a monotone actual descent path. -/
theorem actualDescent_charges_injective (a : ℕ→ℕ) (n : ℕ)
    (hmono : ∀ j<n, a j≤a (j+1)) (s : Finset ℕ) (hs : s⊆Finset.range n)
    (charge : ℕ→ℕ) (hcharge : ∀ j∈s, a j<charge j ∧ charge j≤a (j+1)) :
    Set.InjOn charge (s:Set ℕ) := by
  have H : ∀ j k, j≤k → k≤n → a j≤a k := by
    intro j k hjk hkn
    induction k generalizing j with
    | zero =>
      have he : j=0 := by omega
      subst j
      rfl
    | succ k ih =>
      by_cases he : j=k+1
      · subst j; rfl
      · exact (ih j (by omega) (by omega)).trans (hmono k (by omega))
  intro j hj k hk heq
  have hjc := hcharge j hj
  have hkc := hcharge k hk
  rcases lt_trichotomy j k with hjk|hjk|hjk
  · have h := H (j+1) k (by omega) (Nat.le_of_lt (Finset.mem_range.mp (hs hk)))
    omega
  · exact hjk
  · have h := H (k+1) j (by omega) (Nat.le_of_lt (Finset.mem_range.mp (hs hj)))
    omega

/-- If the longest active descriptor length decreases under a near
child, an actual original representative was reached in that step.
The base descriptor list is unchanged; nothing is charged to an
unchanged longest length. -/
theorem actualDescent_near_drop_charge
    (A : ℕ→ℝ) {q N a₀ t₀ a a' L L' : ℕ} (hq : 0<q)
    (hLa : ∃ desc∈listedMaskDescriptors A q N a₀ t₀, a<desc.1 ∧ desc.2.1=L)
    (hL' : ∀ desc∈listedMaskDescriptors A q N a₀ t₀, a'<desc.1 → desc.2.1≤L')
    (hdrop : L'<L) :
    ∃ p∈actualDescentRepresentatives A q N, a<p ∧ p≤a' := by
  obtain ⟨desc,hd,ha,hL⟩ := hLa
  refine ⟨desc.1,actualDescent_descriptor_representative A hq desc hd,ha,?_⟩
  by_contra! H
  have h := hL' desc hd H
  omega

end
end Falconer
