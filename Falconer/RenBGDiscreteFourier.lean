import Mathlib.Analysis.Fourier.ZMod
import Mathlib.Data.Complex.Norm
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

namespace Falconer
noncomputable section
open Finset BigOperators Complex
open scoped BigOperators
open Classical

/-- Exact finite Fourier characters at the genuine modulus. -/
theorem renBG_char_orthog (N : ℕ) [NeZero N] (t : ZMod N) :
    (∑ i : ZMod N,ZMod.stdAddChar (t*i))=if t=0 then (N:ℂ) else 0 := by
  split_ifs with h
  · simp [h,ZMod.card]
  · exact AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar N h)

theorem renBG_char_conj (N : ℕ) [NeZero N] (t : ZMod N) :
    starRingEnd ℂ (ZMod.stdAddChar t)=ZMod.stdAddChar (-t) := by
  rw [AddChar.map_neg_eq_inv]
  rw [ZMod.stdAddChar_apply]
  exact (Circle.coe_inv_eq_conj (ZMod.toCircle t)).symm

/-- Exact Plancherel for the finite bilinear phase. -/
theorem renBG_discrete_plancherel (N : ℕ) [NeZero N] (v : ZMod N→ℂ) :
    ∑ i : ZMod N, ‖∑ j : ZMod N,ZMod.stdAddChar (j*i)*v j‖^2 =
      (N:ℝ)*∑ j : ZMod N,‖v j‖^2 := by
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_mul,Complex.ofReal_natCast,Complex.ofReal_sum,
    ←Complex.normSq_eq_norm_sq, ←Complex.mul_conj]
  calc
    _ = ∑ i : ZMod N,∑ j : ZMod N,∑ k : ZMod N,
        ZMod.stdAddChar ((j-k)*i)*v j*starRingEnd ℂ (v k) := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [map_sum,Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro j hj
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k hk
      rw [map_mul (starRingEnd ℂ),renBG_char_conj]
      rw [sub_mul,sub_eq_add_neg,AddChar.map_add_eq_mul]
      ring
    _ = ∑ j : ZMod N,∑ k : ZMod N,
        (∑ i : ZMod N,ZMod.stdAddChar ((j-k)*i))*v j*starRingEnd ℂ (v k) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j hj
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro k hk
      rw [Finset.sum_mul,Finset.sum_mul]
    _ = _ := by
      simp_rw [renBG_char_orthog,sub_eq_zero,ite_mul,zero_mul]
      simp [Finset.mul_sum,mul_assoc]

/-- Cauchy-Schwarz finite bilinear phase bound, squared form. This is
the high-dimensional mass estimate underlying elementary bilinear Fourier
decay when α>1/2. -/
theorem renBG_discrete_bilinear (N : ℕ) [NeZero N]
    (u v : ZMod N→ℂ) :
    ‖∑ i : ZMod N,∑ j : ZMod N,u i*v j*ZMod.stdAddChar (j*i)‖^2 ≤
      (N:ℝ)*(∑ i : ZMod N,‖u i‖^2)*(∑ j : ZMod N,‖v j‖^2) := by
  let V (i:ZMod N) := ∑ j:ZMod N,ZMod.stdAddChar (j*i)*v j
  have he : (∑ i:ZMod N,∑ j:ZMod N,u i*v j*ZMod.stdAddChar (j*i)) =
      ∑ i : ZMod N,u i*V i := by
    apply Finset.sum_congr rfl
    intro i hi
    unfold V
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    ring
  rw [he]
  have hn : ‖∑ i:ZMod N,u i*V i‖≤∑ i:ZMod N,‖u i‖*‖V i‖ := by
    simpa only [norm_mul] using norm_sum_le (Finset.univ : Finset (ZMod N)) (fun i=>u i*V i)
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (s:=Finset.univ)
    (f:=fun i:ZMod N=>‖u i‖) (g:=fun i:ZMod N=>‖V i‖)
  calc
    _ ≤ (∑ i:ZMod N,‖u i‖*‖V i‖)^2 := pow_le_pow_left₀ (norm_nonneg _) hn 2
    _ ≤ (∑ i:ZMod N,‖u i‖^2)*(∑ i:ZMod N,‖V i‖^2) := hcs
    _ = _ := by rw [renBG_discrete_plancherel]; ring

end
end Falconer
