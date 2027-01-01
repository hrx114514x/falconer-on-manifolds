import Falconer.RenDyadicNets

namespace Falconer
noncomputable section

/-- Exact small-power slack for the actual product→strong-slice
reduction. The integer uniform degree is chosen by a floor, not
an unverified real degree surrogate. -/
theorem ren_product_strong_numeric_slack
    (δ q η L Ls ax aD bT : ℝ)
    (hδ : 0<δ) (hδ1 : δ≤1) (hη : 0<η) (hηq : 2*η≤q)
    (hsmall : δ^η<1/2) (hL0 : 0≤L) (hLs0 : 0≤Ls)
    (hL : L≤δ^(-η)) (hLs : Ls≤δ^(-η))
    (hax : δ^η≤ax) (haD : δ^η≤aD) (hbT : bT≤δ^(-η)) :
    ∃ D : ℕ, 0<D ∧ (D:ℝ)*δ^q≤aD ∧
      δ^(-2*q+12*η)*L≤D*(ax/δ^q) ∧
      δ^(5*η)*(bT/δ^(2*q))*L≤D*(ax/δ^q) ∧
      Ls*L*(bT/δ^(2*q))≤D*δ^(-q-12*η) ∧
      δ^(12*η)<(δ^(5*η))^2/2 := by
  let x := δ^(-q+η)
  let D := ⌊x⌋₊
  have hx : 0<x := Real.rpow_pos_of_pos hδ _
  have he : δ^(-q+2*η)=x*δ^η := by rw [←Real.rpow_add hδ]; congr 1 <;> ring
  have hge : 1≤δ^(-q+2*η) := by
    simpa using Real.rpow_le_rpow_of_exponent_ge hδ hδ1 (show -q+2*η≤0 by linarith)
  have hx2 : 2≤x := by rw [he] at hge; nlinarith [mul_le_mul_of_nonneg_left hsmall.le hx.le]
  have hDx : (D:ℝ)≤x := Nat.floor_le hx.le
  have hDlower : x-1≤(D:ℝ) := by linarith [Nat.lt_floor_add_one x]
  have hDhalf : x/2≤(D:ℝ) := by linarith
  have hDpower : δ^(-q+2*η)≤D := by rw [he]; exact (by simpa using mul_le_mul_of_nonneg_left hsmall.le hx.le : x*δ^η≤x/2).trans hDhalf
  have hD : 0<D := by exact_mod_cast (show 0<(D:ℝ) by linarith [hge.trans hDpower])
  have hq0 : 0<δ^q := Real.rpow_pos_of_pos hδ _
  have h2q0 : 0<δ^(2*q) := Real.rpow_pos_of_pos hδ _
  have hax' : δ^(-q+η)≤ax/δ^q := by
    apply (le_div_iff₀ hq0).mpr
    rw [←Real.rpow_add hδ,show -q+η+q=η by ring]
    exact hax
  have hbT' : bT/δ^(2*q)≤δ^(-2*q-η) := by
    apply (div_le_iff₀ h2q0).mpr
    rw [←Real.rpow_add hδ,show -2*q-η+2*q= -η by ring]
    exact hbT
  have hprod : δ^(-2*q+3*η)≤D*(ax/δ^q) := by
    rw [show -2*q+3*η=(-q+2*η)+(-q+η) by ring,Real.rpow_add hδ]
    exact mul_le_mul hDpower hax' (Real.rpow_nonneg hδ.le _) (Nat.cast_nonneg _)
  refine ⟨D,hD,?_,?_,?_,?_,?_⟩
  · calc
      _ ≤ x*δ^q := mul_le_mul_of_nonneg_right hDx hq0.le
      _ = δ^η := by rw [←Real.rpow_add hδ]; congr 1 <;> ring
      _ ≤ _ := haD
  · calc
      _ ≤ δ^(-2*q+12*η)*δ^(-η) := mul_le_mul_of_nonneg_left hL (Real.rpow_nonneg hδ.le _)
      _ = δ^(-2*q+11*η) := by rw [←Real.rpow_add hδ]; congr 1 <;> ring
      _ ≤ δ^(-2*q+3*η) := Real.rpow_le_rpow_of_exponent_ge hδ hδ1 (by linarith)
      _ ≤ _ := hprod
  · calc
      _ ≤ δ^(5*η)*δ^(-2*q-η)*δ^(-η) := mul_le_mul
        (mul_le_mul_of_nonneg_left hbT' (Real.rpow_nonneg hδ.le _)) hL hL0 (by positivity)
      _ = δ^(-2*q+3*η) := by rw [←Real.rpow_add hδ,←Real.rpow_add hδ]; congr 1 <;> ring
      _ ≤ _ := hprod
  · calc
      _ ≤ δ^(-η)*δ^(-η)*δ^(-2*q-η) := by
        calc
          _ ≤ Ls*L*δ^(-2*q-η) := mul_le_mul_of_nonneg_left hbT' (mul_nonneg hLs0 hL0)
          _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul hLs hL hL0 (Real.rpow_nonneg hδ.le _)) (Real.rpow_nonneg hδ.le _)
      _ = δ^(-2*q-3*η) := by rw [←Real.rpow_add hδ,←Real.rpow_add hδ]; congr 1 <;> ring
      _ ≤ δ^(-2*q-10*η) := Real.rpow_le_rpow_of_exponent_ge hδ hδ1 (by linarith)
      _ = δ^(-q+2*η)*δ^(-q-12*η) := by rw [←Real.rpow_add hδ]; congr 1 <;> ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hDpower (Real.rpow_nonneg hδ.le _)
  · have hp : 0<δ^η := Real.rpow_pos_of_pos hδ _
    have hsmall2 : δ^(2*η)<1/2 := by
      rw [two_mul,Real.rpow_add hδ]
      nlinarith
    have he' : δ^(12*η)=δ^(10*η)*δ^(2*η) := by rw [←Real.rpow_add hδ]; congr 1 <;> ring
    have hsquare : (δ^(5*η))^2=δ^(10*η) := by rw [pow_two,←Real.rpow_add hδ]; congr 1 <;> ring
    rw [he',hsquare]
    simpa using mul_lt_mul_of_pos_left hsmall2 (Real.rpow_pos_of_pos hδ (10*η))

end
end Falconer
