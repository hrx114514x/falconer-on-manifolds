import Falconer.RenScalarCoefficientBin
import Falconer.RenScalarApproxAddEnergy

namespace Falconer
noncomputable section
open Classical Finset Set
open scoped BigOperators
set_option maxHeartbeats 250000

/-- A discrete substitute for the overlap step in OSW Lemma 3.2.
Many translates of a separated projected set with bounded shifts
must collide at the original mesh, in distinct translates. -/
theorem renOSW_translated_projection_overlap {ι : Type*} [Fintype ι]
    (p : ι → ℝ) (M : ℕ) (t : Fin M → ℝ) {h B C : ℝ}
    (hh : 0 < h) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hp : ∀i, |p i| ≤ B) (ht : ∀k, |t k| ≤ C)
    (hsep : ∀i j, i ≠ j → h ≤ |p i-p j|)
    (hlarge : 2*(B+C)/h+2 < (M:ℝ)*(Fintype.card ι:ℝ)) :
    ∃ k l : Fin M, k ≠ l ∧ ∃ i j : ι, |p i+t k-(p j+t l)| < h := by
  let z : Fin M × ι → ℝ := fun a => p a.2+t a.1
  have hzb (a : Fin M × ι) : |z a| ≤ B+C :=
    (abs_add_le _ _).trans (add_le_add (hp _) (ht _))
  have H := renCoefficientBins_card (Finset.univ : Finset (Fin M × ι))
    z (add_nonneg hB hC) hh (fun a _ => hzb a)
  have hn : ¬ Function.Injective (fun a : Fin M × ι => ⌊z a/h⌋) := by
    intro Hi
    rw [Finset.card_image_of_injective _ Hi,Finset.card_univ,Fintype.card_prod,Fintype.card_fin,Nat.cast_mul] at H
    exact (not_lt_of_ge H) hlarge
  unfold Function.Injective at hn
  push_neg at hn
  obtain ⟨a,b,hab,hne⟩ := hn
  have he : |z a-z b| < h := by
    have H' := Int.floor_le (z a/h)
    have H'' := Int.lt_floor_add_one (z a/h)
    have K' := Int.floor_le (z b/h)
    have K'' := Int.lt_floor_add_one (z b/h)
    rw [hab] at H' H''
    rw [abs_lt]
    constructor
    · have Hd : -1 < z a/h-z b/h := by linarith
      rw [←sub_div] at Hd
      exact (by simpa using (lt_div_iff₀ hh).mp Hd)
    · have Hd : z a/h-z b/h < 1 := by linarith
      rw [←sub_div] at Hd
      exact (div_lt_iff₀ hh).mp Hd |>.trans_eq (one_mul _)
  have hk : a.1 ≠ b.1 := by
    intro hk
    have hij : a.2 ≠ b.2 := fun hij => hne (Prod.ext hk hij)
    unfold z at he
    rw [hk,add_sub_add_right_eq_sub] at he
    exact (not_lt_of_ge (hsep _ _ hij)) he
  exact ⟨a.1,b.1,hk,a.2,b.2,he⟩

end
end Falconer
