import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic
import Falconer.RegularTreeLabels

/-! Physical branching capacity for actual dyadic addresses, valid
for every retained subset of the original finest leaves. -/

namespace Falconer
namespace FrostmanCube

theorem dyadic_prefix_card_bound {d a b : ℕ} (S : Finset (List (Fin d → Bool)))
    (p : List (Fin d → Bool))
    (hlen : ∀ x ∈ S, x.length = b)
    (hprefix : ∀ x ∈ S, x.take a = p) :
    S.card ≤ 2^(d*(b-a)) := by
  classical
  let f : S → List.Vector (Fin d → Bool) (b-a) := fun x =>
    ⟨x.val.drop a, by simp [hlen x.val x.property]⟩
  have hf : Function.Injective f := by
    intro x y he
    apply Subtype.ext
    have hd : x.val.drop a = y.val.drop a := congrArg Subtype.val he
    calc
      x.val = x.val.take a ++ x.val.drop a := (List.take_append_drop a x.val).symm
      _ = y.val.take a ++ y.val.drop a := by rw [hprefix x.val x.property, hprefix y.val y.property, hd]
      _ = y.val := List.take_append_drop a y.val
  have h := Fintype.card_le_of_injective f hf
  simpa [Fintype.card_fun, ← pow_mul] using h

theorem dyadic_labelChildren_card_bound {d N a b : ℕ}
    (s : Finset {l : List (Fin d → Bool) // l.length = N})
    (old : {l : List (Fin d → Bool) // l.length = N} → List ℕ)
    (x : {l : List (Fin d → Bool) // l.length = N})
    (hab : a ≤ b) (hb : b ≤ N) :
    (regularLabelChildren s (fun l => l.val.take a) (fun l => l.val.take b) old x).card
      ≤ 2^(d*(b-a)) := by
  apply dyadic_prefix_card_bound _ (x.val.take a)
  · intro y hy
    obtain ⟨l,_,rfl⟩ := Finset.mem_image.mp hy
    simp [l.property,Nat.min_eq_left hb]
  · intro y hy
    obtain ⟨l,hl,rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨_,hp,_⟩ := Finset.mem_filter.mp hl
    simpa [List.take_take,Nat.min_eq_left hab] using hp

end FrostmanCube
end Falconer
