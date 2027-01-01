import Falconer.RenFurstExponent

namespace Falconer
noncomputable section

/-- Real threshold, with the exact finite universe P^m, so rounding
does not introduce a separate ε loss in the tuple averaging. -/
theorem renFurst_freeze_secondary {α β : Type*}
    [DecidableEq α] [DecidableEq β] (A : Finset α) (P : Finset β) (m : ℕ)
    (hP : P.Nonempty) (F : α → Finset (Fin m → P))
    (N : ℝ) (hN : ∀ a∈A, N ≤ ((F a).card:ℝ)) :
    ∃ b : Fin m → P,
      (A.card:ℝ)*N ≤ ((A.filter (fun a => b∈F a)).card:ℝ)*(P.card:ℝ)^m := by
  classical
  let V : Finset (Fin m → P) := Finset.univ
  obtain ⟨p,hp⟩ := hP
  have hV : V.Nonempty := ⟨fun _ => ⟨p,hp⟩,by simp [V]⟩
  let n : ℕ := ⌈N⌉₊
  have hn : ∀ a∈A, n ≤ (F a).card := fun a ha => Nat.ceil_le.mpr (hN a ha)
  obtain ⟨b,hb,hcard⟩ := renFurst_freeze A V F hV (by simp [V]) n hn
  refine ⟨b,?_⟩
  have hcard' : (n:ℝ)*(A.card:ℝ) ≤
      ((A.filter (fun a => b∈F a)).card:ℝ)*(V.card:ℝ) := by exact_mod_cast hcard
  have hVcard : V.card = P.card^m := by simp [V,Fintype.card_fun]
  rw [hVcard,Nat.cast_pow] at hcard'
  calc
    _ ≤ (n:ℝ)*(A.card:ℝ) := by
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right (Nat.le_ceil N) (by positivity)
    _ ≤ _ := hcard'

end
end Falconer
