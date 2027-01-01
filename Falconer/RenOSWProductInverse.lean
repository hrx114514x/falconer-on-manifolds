import Falconer.RenOSWDyadicEnergy
import Falconer.RenScalarFiniteFejerTail
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

namespace Falconer
noncomputable section
open Set Finset Filter Metric
open scoped BigOperators
open Classical
set_option maxHeartbeats 1500000

/-- Genuine maximum coordinate difference in a nonempty tuple. -/
def renOSW_maxDiff (n : ℕ) (z : Fin (n+1)→ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun i=>|z i|)

theorem renOSW_maxDiff_le (n : ℕ) (z : Fin (n+1)→ℝ) (r : ℝ) :
    renOSW_maxDiff n z≤r ↔ ∀ i, |z i|≤r := by
  unfold renOSW_maxDiff
  simp [Finset.sup'_le_iff]

theorem renOSW_maxDiff_attained (n : ℕ) (z : Fin (n+1)→ℝ) :
    ∃ i, renOSW_maxDiff n z=|z i| := by
  unfold renOSW_maxDiff
  obtain ⟨i,hi,h⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun i:Fin (n+1)=>|z i|)
  exact ⟨i,h⟩

/-- Product cap factorization on all genuine original tuples. No artificial
independence assumptions beyond the explicit product law. -/
theorem renOSW_product_cap {ι : Type*} [Fintype ι] (w x : ι→ℝ) (n : ℕ)
    (hw : ∀ i,0≤w i) (f:Fin (n+1)→ι) {r B : ℝ} (hB : 0≤B)
    (hball : ∀ c, (∑ j,if |x j-c|≤r then w j else 0)≤B) :
    (∑ g:Fin (n+1)→ι,
      if renOSW_maxDiff n (fun i=>x (f i)-x (g i))≤r
      then renFiniteSumWeight w (n+1) g else 0)≤B^(n+1) := by
  have hprod (g:Fin (n+1)→ι) :
      (if renOSW_maxDiff n (fun i=>x (f i)-x (g i))≤r then renFiniteSumWeight w (n+1) g else 0) =
        ∏ i:Fin (n+1),if |x (g i)-x (f i)|≤r then w (g i) else 0 := by
    by_cases h : ∀ i,|x (f i)-x (g i)|≤r
    · rw [if_pos ((renOSW_maxDiff_le n _ r).mpr h)]
      unfold renFiniteSumWeight
      apply Finset.prod_congr rfl
      intro i hi
      rw [abs_sub_comm,if_pos (h i)]
    · rw [if_neg (fun hh=>h ((renOSW_maxDiff_le n _ r).mp hh))]
      push_neg at h
      obtain ⟨i,hi⟩ := h
      symm
      apply Finset.prod_eq_zero (i:=i) (Finset.mem_univ _)
      rw [abs_sub_comm,if_neg (not_le.mpr hi)]
  calc
    _ = ∑ g:Fin (n+1)→ι,∏ i:Fin (n+1),if |x (g i)-x (f i)|≤r then w (g i) else 0 :=
      Finset.sum_congr rfl (fun g _=>hprod g)
    _ = ∏ i:Fin (n+1),∑ j:ι,if |x j-x (f i)|≤r then w j else 0 :=
      (Fintype.prod_sum (fun (i:Fin (n+1)) (j:ι)=>if |x j-x (f i)|≤r then w j else 0)).symm
    _ ≤ ∏ i:Fin (n+1),B := Finset.prod_le_prod
      (fun i _=>Finset.sum_nonneg (fun j _=>by split; exact hw _; exact le_rfl))
      (fun i _=>hball _)
    _ = _ := by simp

/-- For nκ≥2, the product law satisfies a quadratic ball cap and has
uniform inverse maximum-coordinate energy on every row. -/
theorem renOSW_product_inverse_energy {ι : Type*} [Fintype ι]
    (w x : ι→ℝ) (n N : ℕ) {κ C : ℝ}
    (hκ : 0<κ) (hC : 0≤C) (hn : 2≤((n+1:ℕ):ℝ)*κ)
    (hw : ∀ i,0≤w i) (ht : ∑ i,w i=1)
    (hball : ∀ c r, renDepthRadius N≤r → r≤1 →
      (∑ j,if |x j-c|≤r then w j else 0)≤C*r^κ) :
    ∀ f:Fin (n+1)→ι,
      (∑ g:Fin (n+1)→ι,renFiniteSumWeight w (n+1) g/
        (max (renDepthRadius N) (renOSW_maxDiff n (fun i=>x (f i)-x (g i)))))≤1+4*C^(n+1) := by
  intro f
  apply renOSW_dyadic_inverse_energy _ _ N
    (renFiniteSumWeight_nonneg w hw _) (renFiniteSumWeight_total w ht _) (by positivity)
  intro r hr hr1
  have hr0 : 0<r := (renDepthRadius_pos N).trans_le hr
  calc
    _ ≤ (C*r^κ)^(n+1) := renOSW_product_cap w x n hw f (by positivity) (fun c=>hball c r hr hr1)
    _ = C^(n+1)*r^(κ*((n+1:ℕ):ℝ)) := by
      rw [mul_pow,←Real.rpow_mul_natCast hr0.le]
    _ ≤ C^(n+1)*r^(2:ℝ) := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_ge hr0 hr1 (by simpa [mul_comm] using hn)) (by positivity)
    _ = _ := by rw [Real.rpow_two]

end
end Falconer
