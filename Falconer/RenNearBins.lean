import Falconer.RenNearGeom

/-! Each actual tube contributes at most 13^(d−1) distinct projected
child bins, uniformly in the subdivision parameter R. -/
namespace Falconer
noncomputable section
open Set
open scoped ENNReal BigOperators
open Classical
set_option maxHeartbeats 2000000

variable {κ Y : Type*} [Fintype κ]

theorem renNearCard_of_bin_diam {R : ℕ} (P : Finset Y) (f : Y → κ → Fin R)
    (hf : Function.Injective f)
    (hP : ∀ x∈P, ∀ y∈P, ∀ j, |((f x j).val:ℝ)-(f y j).val| ≤ 6) :
    P.card ≤ 13^(Fintype.card κ) := by
  classical
  by_cases h : P.Nonempty
  · obtain ⟨x₀,hx₀⟩ := h
    let q : P → κ → ℤ := fun x j => ((f x j).val:ℤ)-(f x₀ j).val+6
    have hq (x : P) (j : κ) : 0 ≤ q x j ∧ q x j < 13 := by
      have hh := abs_le.mp (hP x x.property x₀ hx₀ j)
      have h₁ : -(6:ℤ) ≤ (f x j).val-(f x₀ j).val := by exact_mod_cast hh.1
      have h₂ : (f x j).val-(f x₀ j).val ≤ (6:ℤ) := by exact_mod_cast hh.2
      dsimp [q]
      omega
    let F : P → κ → Fin 13 := fun x j => ⟨(q x j).toNat,by have hh := hq x j; omega⟩
    have hinj : Function.Injective F := by
      intro x y he
      apply Subtype.ext
      apply hf
      funext j
      apply Fin.ext
      have hh := congrArg (fun g : κ → Fin 13 => (g j).val) he
      change (q x j).toNat = (q y j).toNat at hh
      have hx := (hq x j).1
      have hy := (hq y j).1
      dsimp [q] at hh hx hy
      omega
    have hcard := Fintype.card_le_of_injective F hinj
    simpa using hcard
  · rw [Finset.not_nonempty_iff_eq_empty.mp h]
    simp

variable {n l R : ℕ}

abbrev RenNearCoord (n l : ℕ) := Fin (n+2) ⊕ Fin l

def renNearAddress (u : RenGridAddress n (Fin R) (Fin l → Fin R)) : RenNearCoord n l → Fin R :=
  Sum.elim u.1 u.2

def renNearProjAddress (p : (Fin (n+1) → Fin R) × (Fin l → Fin R)) :
    (Fin (n+1) ⊕ Fin l) → Fin R :=
  Sum.elim p.1 p.2

theorem renNearProjAddress_injective : Function.Injective (renNearProjAddress (n:=n) (l:=l) (R:=R)) := by
  intro x y h
  apply Prod.ext
  · funext j; exact congrFun h (Sum.inl j)
  · funext j; exact congrFun h (Sum.inr j)

def renNearProjectedBins (a v o : RenNearCoord n l → ℝ) (i : Fin (n+2)) (b w : ℝ) :
    Finset ((Fin (n+1) → Fin R) × (Fin l → Fin R)) :=
  Finset.univ.filter (fun p => ∃ u : RenGridAddress n (Fin R) (Fin l → Fin R),
    p = (renGridDelete i u.1,u.2) ∧
    (renNearCell o b (renNearAddress u) ∩ renNearTube a v w).Nonempty)

theorem renNearProjectedBins_mem (a v o : RenNearCoord n l → ℝ) (i : Fin (n+2)) (b w : ℝ)
    (u : RenGridAddress n (Fin R) (Fin l → Fin R))
    (hu : (renNearCell o b (renNearAddress u) ∩ renNearTube a v w).Nonempty) :
    (renGridDelete i u.1,u.2)∈renNearProjectedBins a v o i b w :=
  Finset.mem_filter.mpr ⟨Finset.mem_univ _,u,rfl,hu⟩

theorem renNearProjectedBins_card (a v o : RenNearCoord n l → ℝ) (i : Fin (n+2)) {b w : ℝ}
    (hb : 0 < b) (hw : w ≤ b) (hR : 1 ≤ R)
    (hs : ∀ j ≠ Sum.inl i, (R:ℝ)*|v j| ≤ |v (Sum.inl i)|) :
    (renNearProjectedBins (R:=R) a v o i b w).card ≤ 13^(n+1+l) := by
  apply (renNearCard_of_bin_diam _ renNearProjAddress renNearProjAddress_injective ?_).trans
  · simp
  · intro p hp q hq j
    obtain ⟨u,rfl,x,hx⟩ := (Finset.mem_filter.mp hp).2
    obtain ⟨u',rfl,y,hy⟩ := (Finset.mem_filter.mp hq).2
    cases j with
    | inl j =>
      exact renNearTube_bin_dist a v o (Sum.inl i) hb hw hR hs _ _ hx hy (Sum.inl (i.succAbove j))
        (fun he => Fin.succAbove_ne _ _ (Sum.inl.inj he))
    | inr j =>
      exact renNearTube_bin_dist a v o (Sum.inl i) hb hw hR hs _ _ hx hy (Sum.inr j) (by simp)

end
end Falconer
