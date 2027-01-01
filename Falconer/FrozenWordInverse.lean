import Falconer.ShellInverse
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Algebra.MonoidAlgebra.Support
import Mathlib.Algebra.FreeMonoid.Basic

/-! Freeze the scalar jet coefficients in the angular variable only after
evaluating them at the moving stationary point. The fixed-parameter
coefficient tables then inhabit a noncommutative word ring. Multiplication is
concatenation, and the inverse recurrence does not increase the order budget. -/
open scoped PowerSeries Pointwise
namespace Falconer

abbrev FrozenWord (ι : Type*) := MonoidAlgebra ℂ (FreeMonoid ι)

/-- Degree filtration by the maximum length of a supported derivative word. -/
noncomputable def frozenWordOrder (ι : Type*) (n : ℕ) : AddSubgroup (FrozenWord ι) where
  carrier := {a | ∀ w : FreeMonoid ι, n < w.length → a w = 0}
  zero_mem' _ _ := rfl
  add_mem' ha hb w hw := by rw [Finsupp.add_apply, ha w hw, hb w hw, add_zero]
  neg_mem' ha w hw := by rw [Finsupp.neg_apply, ha w hw, neg_zero]

theorem frozenWordOrder_mul {ι : Type*} {i j : ℕ} {a b : FrozenWord ι}
    (ha : a ∈ frozenWordOrder ι i) (hb : b ∈ frozenWordOrder ι j) :
    a * b ∈ frozenWordOrder ι (i+j) := by
  classical
  intro w hw
  apply Finsupp.not_mem_support_iff.mp
  intro h
  obtain ⟨u, hu, v, hv, e⟩ := Finset.mem_mul.mp (MonoidAlgebra.support_mul a b h)
  have hu' : u.length ≤ i := le_of_not_gt fun hlt =>
    (Finsupp.mem_support_iff.mp hu) (ha u hlt)
  have hv' : v.length ≤ j := le_of_not_gt fun hlt =>
    (Finsupp.mem_support_iff.mp hv) (hb v hlt)
  rw [← e, FreeMonoid.length_mul] at hw
  omega

theorem frozenWordOrder_scalar {ι : Type*} (c : ℂ) :
    algebraMap ℂ (FrozenWord ι) c ∈ frozenWordOrder ι 0 := by
  classical
  intro w hw
  change (Finsupp.single 1 c : FrozenWord ι) w = 0
  apply Finsupp.single_eq_of_ne
  intro he
  rw [← he, FreeMonoid.length_one] at hw
  exact (Nat.lt_irrefl 0 hw)

noncomputable def frozenWordScalarUnit (ι : Type*) (c : ℂˣ) : (FrozenWord ι)ˣ :=
  c.map (algebraMap ℂ (FrozenWord ι))

/-- Each inverse coefficient is still a finite constant-coefficient
differential expression of order at most twice its frequency order. -/
theorem frozenWord_inverse_order {ι : Type*} (L : (FrozenWord ι)⟦X⟧) (c : ℂˣ)
    (hL : ∀ n, PowerSeries.coeff (FrozenWord ι) n L ∈ frozenWordOrder ι (2*n)) (n : ℕ) :
    PowerSeries.coeff (FrozenWord ι) n (ShellInverse.inverse L (frozenWordScalarUnit ι c)) ∈
      frozenWordOrder ι (2*n) :=
  ShellInverse.inverse_coeff_order_le L _ (frozenWordOrder ι)
    (fun ha hb => frozenWordOrder_mul ha hb) (frozenWordOrder_scalar (↑c⁻¹ : ℂ)) hL n

section Evaluation

variable {ι M : Type*} [AddCommMonoid M] [Module ℂ M]

/-- Any family of complex-linear coordinate derivatives on a symbol space
realizes the word table, preserving multiplication as composition. -/
noncomputable def frozenWordEval (D : ι → Module.End ℂ M) :
    FrozenWord ι →ₐ[ℂ] Module.End ℂ M :=
  MonoidAlgebra.lift ℂ (FreeMonoid ι) (Module.End ℂ M) (FreeMonoid.lift D)

theorem frozenWordEval_single (D : ι → Module.End ℂ M) (w : FreeMonoid ι) (c : ℂ) :
    frozenWordEval D (Finsupp.single w c) = c • FreeMonoid.lift D w := by
  exact MonoidAlgebra.lift_single _ _ _

theorem frozenWordEval_mul_apply (D : ι → Module.End ℂ M) (P Q : FrozenWord ι) (f : M) :
    frozenWordEval D (P * Q) f = frozenWordEval D P (frozenWordEval D Q f) := by
  rw [map_mul]
  rfl

theorem frozenWord_cancel_eval (D : ι → Module.End ℂ M) (L : (FrozenWord ι)⟦X⟧)
    (c : ℂˣ) (hL : PowerSeries.constantCoeff (FrozenWord ι) L = frozenWordScalarUnit ι c)
    {J n : ℕ} (hn : n < J) (f : M) :
    frozenWordEval D
      (PowerSeries.coeff (FrozenWord ι) n
        (ShellInverse.jet J L * ShellInverse.jet J (ShellInverse.inverse L (frozenWordScalarUnit ι c))))
      f = if n = 0 then f else 0 := by
  rw [ShellInverse.coeff_cancel_of_lt L _ hL hn]
  split_ifs <;> simp

end Evaluation
end Falconer
