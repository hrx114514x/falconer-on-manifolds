import Falconer.RenGraphProductSliceImage

namespace Falconer
noncomputable section
open Classical Finset
variable {d : ℕ}

/-- A real bounded interval of length at least δ^η contains at least
δ^(-1+η) original levels of a translated δ-grid, taking its left
endpoint as the grid origin. No rounding loss in the lower bound. -/
theorem renSlice_interval_grid
    (δ η By a b : ℝ) (hδ : 0<δ) (hδ1 : δ≤1) (hBy : 0≤By)
    (ha : |a|≤By) (hb : |b|≤By) (hlen : δ^η≤b-a) :
    ∃ Y : Finset ℤ,Y.Nonempty ∧ δ^(-1+η)≤(Y.card:ℝ) ∧
      (Y.card:ℝ)≤(2*By+1)/δ ∧ ∀ y∈Y,a≤a+δ*(y:ℝ) ∧ a+δ*(y:ℝ)≤b ∧ |a+δ*(y:ℝ)|≤By := by
  let n := ⌊(b-a)/δ⌋₊
  let Y := (Finset.range (n+1)).image (fun j:ℕ=>(j:ℤ))
  have hba : 0≤b-a := (Real.rpow_nonneg hδ.le η).trans hlen
  have hYc : Y.card=n+1 := by
    rw [Finset.card_image_of_injective _ (by intro x y h; change (x:ℤ)=(y:ℤ) at h; exact_mod_cast h),Finset.card_range]
  have hn : (n:ℝ)≤(b-a)/δ := Nat.floor_le (by positivity)
  have hn' : (b-a)/δ≤(n:ℝ)+1 := (Nat.lt_floor_add_one _).le
  have hby : b-a≤2*By := by linarith [(abs_le.mp ha).1,(abs_le.mp hb).2]
  refine ⟨Y,Finset.card_pos.mp (by rw [hYc]; omega),?_,?_,?_⟩
  · rw [hYc,Nat.cast_add,Nat.cast_one]
    apply ((le_div_iff₀ hδ).mpr ?_).trans hn'
    calc
      _ = δ^(-1+η)*δ^(1:ℝ) := by rw [Real.rpow_one]
      _ = δ^η := by rw [←Real.rpow_add hδ]; congr 1 <;> ring
      _ ≤ _ := hlen
  · rw [hYc,Nat.cast_add,Nat.cast_one]
    apply (le_div_iff₀ hδ).mpr
    have hh := (le_div_iff₀ hδ).mp hn
    nlinarith
  · intro y hy
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hy
    have hj' : j≤n := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
    have hJ : (j:ℝ)≤(n:ℝ) := by exact_mod_cast hj'
    have hlo : a≤a+δ*((j:ℤ):ℝ) := by push_cast; nlinarith [mul_nonneg hδ.le (Nat.cast_nonneg (α:=ℝ) j)]
    have hhi : a+δ*((j:ℤ):ℝ)≤b := by
      have hh := (le_div_iff₀ hδ).mp (hJ.trans hn)
      push_cast
      linarith
    exact ⟨hlo,hhi,abs_le.mpr ⟨(abs_le.mp ha).1.trans hlo,hhi.trans (abs_le.mp hb).2⟩⟩

end
end Falconer
