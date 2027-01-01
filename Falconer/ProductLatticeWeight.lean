import Mathlib.Analysis.PSeries
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Algebra.BigOperators.Fin

open scoped BigOperators
namespace Falconer

noncomputable def latticeWeight1 (k : ℤ) : ℝ := 1 / (1 + (k : ℝ)^2)

theorem latticeWeight1_pos (k : ℤ) : 0 < latticeWeight1 k := by
  unfold latticeWeight1
  positivity

theorem summable_latticeWeight1 : Summable latticeWeight1 := by
  have h : Summable (fun k : ℤ => 1 / (k : ℝ)^2) :=
    Real.summable_one_div_int_pow.mpr (by decide : 1 < (2 : ℕ))
  have h' : Summable (fun k : ℤ => 1 / (k : ℝ)^2 + if k = 0 then 1 else 0) :=
    h.add (summable_of_ne_finset_zero (s := {0}) (fun k hk => if_neg (by simpa using hk)))
  apply h'.of_nonneg_of_le (fun k => (latticeWeight1_pos k).le)
  intro k
  by_cases hk : k = 0
  · subst k; simp [latticeWeight1]
  · simp only [hk, if_false, add_zero, latticeWeight1]
    exact one_div_le_one_div_of_le (sq_pos_of_ne_zero (by exact_mod_cast hk)) (by linarith)

noncomputable def latticeProductWeight (n : ℕ) (k : Fin n → ℤ) : ℝ :=
  ∏ i, latticeWeight1 (k i)

theorem latticeProductWeight_pos (n : ℕ) (k : Fin n → ℤ) :
    0 < latticeProductWeight n k :=
  Finset.prod_pos (fun i _ => latticeWeight1_pos _)

theorem latticeProductWeight_split (m n : ℕ) (k : Fin m → ℤ) (l : Fin n → ℤ) :
    latticeProductWeight (m+n) (Fin.append k l) =
      latticeProductWeight m k * latticeProductWeight n l := by
  simp [latticeProductWeight, Fin.prod_univ_add]

theorem summable_latticeProductWeight (n : ℕ) : Summable (latticeProductWeight n) := by
  induction n with
  | zero => exact (hasSum_fintype _).summable
  | succ n ih =>
    let e : (Fin (n+1) → ℤ) ≃ ℤ × (Fin n → ℤ) := (Fin.consEquiv (fun _ => ℤ)).symm
    apply e.symm.summable_iff.mp
    have he (p : ℤ × (Fin n → ℤ)) : latticeProductWeight (n+1) (e.symm p) =
        latticeWeight1 p.1 * latticeProductWeight n p.2 := by
      simp [e, latticeProductWeight, Fin.prod_univ_succ, Fin.consEquiv_apply]
    change Summable (fun p : ℤ × (Fin n → ℤ) => latticeProductWeight (n+1) (e.symm p))
    simp_rw [he]
    apply (summable_prod_of_nonneg (fun p => mul_nonneg (latticeWeight1_pos p.1).le
      (latticeProductWeight_pos n p.2).le)).mpr
    refine ⟨fun a => ih.mul_left (latticeWeight1 a), ?_⟩
    simp_rw [tsum_mul_left]
    exact summable_latticeWeight1.mul_right _

/-- The total weight is precisely the product of the one-dimensional
weights; this includes zero spatial dimension. -/
theorem tsum_latticeProductWeight (n : ℕ) :
    (∑' k : Fin n → ℤ, latticeProductWeight n k) =
      (∑' k : ℤ, latticeWeight1 k)^n := by
  induction n with
  | zero =>
    rw [pow_zero]
    exact (tsum_eq_single (Fin.elim0 : Fin 0 → ℤ) (fun k hk =>
      False.elim (hk (Subsingleton.elim _ _)))).trans (by simp [latticeProductWeight])
  | succ n ih =>
    let e : ℤ × (Fin n → ℤ) ≃ (Fin (n+1) → ℤ) := Fin.consEquiv (fun _ => ℤ)
    have he (p : ℤ × (Fin n → ℤ)) : latticeProductWeight (n+1) (e p) =
        latticeWeight1 p.1 * latticeProductWeight n p.2 := by
      simp [e, latticeProductWeight, Fin.prod_univ_succ, Fin.consEquiv_apply]
    have hs : Summable (fun p : ℤ × (Fin n → ℤ) =>
        latticeWeight1 p.1 * latticeProductWeight n p.2) := by
      apply (summable_prod_of_nonneg (fun p => mul_nonneg (latticeWeight1_pos p.1).le
        (latticeProductWeight_pos n p.2).le)).mpr
      refine ⟨fun a => (summable_latticeProductWeight n).mul_left (latticeWeight1 a), ?_⟩
      simp_rw [tsum_mul_left]
      exact summable_latticeWeight1.mul_right _
    rw [← e.tsum_eq (latticeProductWeight (n+1))]
    change (∑' p : ℤ × (Fin n → ℤ), latticeProductWeight (n+1) (e p)) = _
    simp_rw [he]
    rw [hs.tsum_prod' (fun a => (summable_latticeProductWeight n).mul_left (latticeWeight1 a))]
    simp_rw [tsum_mul_left, ih]
    rw [tsum_mul_right, pow_succ']

end Falconer
