import Falconer.ActualFarStationaryPolynomial

open Set Metric MeasureTheory
open scoped BigOperators ContDiff Interval
namespace Falconer
noncomputable section

/-- The true stationary expansion at frequency rD is applied at
r=Vt on the entire actual radial support. Its direct remainder is
paid by the same physical angular derivative contraction. -/
theorem far_stationary_shell_error_from_frequency
    (n j N : ℕ) (D V W U B q : ℝ) (F : ℝ → ℂ) (cp cm : Fin N → ℕ → ℂ)
    (hD : 0<D) (hV : 0<V) (hW : 1≤W) (hB : 0≤B)
    (hfreq : 4*max 1 U ≤ V*D) (hq : 0≤q) (hcontr : 4*W^2/(V*D) ≤ q)
    (H : ∀ r, 0<r → max 1 U≤r*D →
      ‖F r - ∑ i : Fin N, ((realPhaseExp (r*D) 1 *
        ∑ k ∈ Finset.range (j+1), (((r*D)^(-((n:ℝ)/2+k)) : ℝ):ℂ)*cp i k) +
        (realPhaseExp (r*D) (-1) *
        ∑ k ∈ Finset.range (j+1), (((r*D)^(-((n:ℝ)/2+k)) : ℝ):ℂ)*cm i k))‖ ≤
        B*((r*D)^(-((n:ℝ)/2)-(j+1:ℕ))*W^(2*(j+1)+n+3))) :
    ∀ t∈Icc (1/4:ℝ) 4,
      ‖F (V*t) - ∑ i : FarStationaryIndex N j,
        farStationaryTerm n (farStationaryOrder i) V D (farStationarySign i) t
          (farStationaryCoeff cp cm i)‖ ≤ B*W^(n+3)*q^(j+1) := by
  intro t ht
  have ht0 : 0<t := by linarith [ht.1]
  have hmin : max 1 U ≤ V*t*D := by
    have h' := mul_le_mul_of_nonneg_left ht.1 (by positivity : 0≤V*D)
    nlinarith
  have hlam : 1≤V*t*D := (le_max_left 1 U).trans hmin
  have hc : W^2/(V*t*D)≤q := by
    have hd : V*D/4 ≤ V*t*D := by
      have h' := mul_le_mul_of_nonneg_left ht.1 (by positivity : 0≤V*D)
      nlinarith
    calc
      _ ≤ W^2/(V*D/4) := div_le_div_of_nonneg_left (by positivity) (by positivity) hd
      _ = 4*W^2/(V*D) := by ring
      _ ≤ _ := hcontr
  rw [farStationaryPolynomial_eq]
  have Hr := far_stationary_remainder_contraction n j hlam hW hq hB hc
  rw [show -(n:ℝ)/2 = -((n:ℝ)/2) by ring] at Hr
  exact (H (V*t) (mul_pos hV ht0) hmin).trans Hr

end
end Falconer
