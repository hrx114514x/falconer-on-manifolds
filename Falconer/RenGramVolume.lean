import Falconer.RenBushAxisWitness

open Set Submodule
open scoped InnerProductSpace BigOperators
namespace Falconer
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ}

/-- Squared Gram determinant is nonnegative, for arbitrary tuples. -/
theorem renGram_det_nonnegative (v : Fin n → E) : 0 ≤ (renGram v).det := by
  rw [renGram_det_residuals]
  exact Finset.prod_nonneg (fun i _ => sq_nonneg _)

/-- The Gram volume (the square root of the Gram determinant) is the
nonnegative magnitude of the exterior product, expressed in Hilbert
space without choosing an ambient orientation. -/
def renWedgeMagnitude (v : Fin n → E) : ℝ := Real.sqrt (renGram v).det

theorem renWedgeMagnitude_sq (v : Fin n → E) :
    (renWedgeMagnitude v)^2 = (renGram v).det := by
  exact Real.sq_sqrt (renGram_det_nonnegative v)

theorem renWedgeMagnitude_signed (v : Fin n → E) (s : Fin n → ℝ)
    (hs : ∀ i, s i = 1 ∨ s i = -1) :
    renWedgeMagnitude (fun i => s i • v i) = renWedgeMagnitude v := by
  simp [renWedgeMagnitude,renGram_det_signed v s hs]

/-- Translate the actual tube Gram lower bound into the wedge
magnitude used by a multilinear Kakeya interface. -/
theorem renWedgeMagnitude_lower_of_sq (v : Fin n → E) (q : ℝ) (hq : 0 ≤ q)
    (h : q^(2*n)/2 ≤ (renGram v).det) :
    q^n/Real.sqrt 2 ≤ renWedgeMagnitude v := by
  have he := Real.sqrt_le_sqrt h
  rw [Nat.mul_comm 2 n,pow_mul,Real.sqrt_div (by positivity),Real.sqrt_sq (by positivity)] at he
  exact he


end
end Falconer
