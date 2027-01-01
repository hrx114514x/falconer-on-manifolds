import Falconer.ActualFarRemainder
import Falconer.ActualIntrinsicTwoSignSupport

open Set Metric MeasureTheory
open scoped BigOperators ContDiff Interval
namespace Falconer
noncomputable section

abbrev FarStationaryIndex (N j : ℕ) := Fin N × (Bool × Fin (j+1))

def farStationarySign {N j : ℕ} (i : FarStationaryIndex N j) : ℝ :=
  if i.2.1 then 1 else -1

def farStationaryOrder {N j : ℕ} (i : FarStationaryIndex N j) : ℕ := i.2.2

def farStationaryCoeff {N j : ℕ} (cp cm : Fin N → ℕ → ℂ) (i : FarStationaryIndex N j) : ℂ :=
  if i.2.1 then cp i.1 i.2.2 else cm i.1 i.2.2

theorem farStationarySign_cases {N j : ℕ} (i : FarStationaryIndex N j) :
    farStationarySign i = 1 ∨ farStationarySign i = -1 := by
  dsimp [farStationarySign]
  split <;> simp

theorem farStationaryTerm_eq (n k : ℕ) (V D s t : ℝ) (c : ℂ) :
    farStationaryTerm n k V D s t c =
      realPhaseExp (V*t*D) s * (((V*t*D)^(-((n:ℝ)/2+k)) : ℝ):ℂ) * c := by
  unfold farStationaryTerm realPhaseExp
  congr 2
  apply congrArg Complex.exp
  push_cast
  ring

/-- Exact reindexing of the genuine two-sign stationary polynomial,
with physical shell variable t; the subsequent kernel proof uses
the same signed coefficient functions. -/
theorem farStationaryPolynomial_eq (n j N : ℕ) (V D t : ℝ)
    (cp cm : Fin N → ℕ → ℂ) :
    (∑ i : FarStationaryIndex N j,
      farStationaryTerm n (farStationaryOrder i) V D (farStationarySign i) t
        (farStationaryCoeff cp cm i)) =
    ∑ i : Fin N, ((realPhaseExp (V*t*D) 1 *
      ∑ k ∈ Finset.range (j+1), (((V*t*D)^(-((n:ℝ)/2+k)) : ℝ):ℂ)*cp i k) +
      (realPhaseExp (V*t*D) (-1) *
      ∑ k ∈ Finset.range (j+1), (((V*t*D)^(-((n:ℝ)/2+k)) : ℝ):ℂ)*cm i k)) := by
  simp only [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i hi
  simp [Fintype.sum_bool,farStationaryOrder,farStationarySign,farStationaryCoeff]
  simp_rw [farStationaryTerm_eq]
  simp only [mul_assoc,← Finset.mul_sum]
  rw [← Fin.sum_univ_eq_sum_range (fun k : ℕ => (((V*(t*D))^(-(k:ℝ) + -((n:ℝ)/2)) : ℝ):ℂ)*cp i k),
      ← Fin.sum_univ_eq_sum_range (fun k : ℕ => (((V*(t*D))^(-(k:ℝ) + -((n:ℝ)/2)) : ℝ):ℂ)*cm i k)]
  have h (k : Fin (j+1)) : -((n:ℝ)/2+(k:ℕ)) = -((k:ℕ):ℝ) + -((n:ℝ)/2) := by push_cast; ring
  simp_rw [h]

end
end Falconer
