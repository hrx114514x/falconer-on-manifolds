import Falconer.ActualDistanceInverseInsertion
import Falconer.ActualDistanceGaussianBudget

/-! Analytic assembly of the actual finite inverse insertion in the
physical distance convention, with independently bounded composed fibers. -/
open Set Metric MeasureTheory
open scoped ContDiff BigOperators PowerSeries SchwartzMap
namespace Falconer
noncomputable section
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

/-- Genuine positive Gaussian fibers of each frozen inverse-treated
symbol suffice. The high-order coefficient bound and remainder are
consequences of the same finite jet budget; no separate expansion,
cancellation, or remainder hypothesis is imposed. -/
theorem actualDistance_inverse_gaussian_error
    (K : Set V) (hK : IsCompact K) (hzero : (0:V) ∈ K)
    (j : ℕ) {H : ℝ} (hH : 0 < H) :
    ∃ C ≥ (0:ℝ), ∀ (S : (FrozenWord (Fin (Module.finrank ℝ V)))⟦X⟧)
      (u : ℂˣ) (hu : PowerSeries.constantCoeff _ S = (↑(frozenWordScalarUnit (Fin (Module.finrank ℝ V)) u) : FrozenWord _))
      (x : V) (χ : ℝ) (a : SchwartzMap V ℂ)
      (F : SchwartzMap V ℂ → V → ℂ) {h f A W : ℝ},
      0 < h → h ≤ H → 0 < f → 0 ≤ A → 1 ≤ W → W^2/(f*h) ≤ 1 →
      let n := Module.finrank ℝ V
      let basis := stdOrthonormalBasis ℝ V
      let B := fun t => frozenWordEval (frozenSchwartzAxis (fun i => basis i))
        (PowerSeries.coeff _ t (ShellInverse.inverse S (frozenWordScalarUnit _ u))) a
      (∀ l (b : SchwartzMap V ℂ),
        actualDistanceFrozenScalar n l h *
          ∑ σ : Fin l → Fin n, gaussianDirectionWord (F b) (l+l) (repeatedBasisDirections basis σ) 0 =
          χ • (frozenWordEval (frozenSchwartzAxis (fun i => basis i))
            (PowerSeries.coeff _ l S) b) x) →
      (∀ t < j+1, ContDiff ℝ ∞ (F (B t)) ∧ tsupport (F (B t)) ⊆ K ∧
        ∀ i ≤ 2*(j+1)+(n+1), ∀ v ∈ K,
          ‖iteratedFDeriv ℝ i (F (B t)) v‖ ≤ (A*W^(2*t))*W^i) →
      let lam := f*h
      let G := realPhaseExp lam 1 * ((lam^(-(n:ℝ)/2):ℝ):ℂ)
      ‖(∑ t ∈ Finset.range (j+1), ((lam⁻¹:ℝ):ℂ)^t *
        ((realPhaseExp f h * ∫ v : V, F (B t) v * gaussianWeight (((f/2:ℝ):ℂ)*Complex.I) v)/G)) -
          χ • a x‖ ≤ C*A*(W^2/lam)^(j+1)*W^(n+2) := by
  obtain ⟨C,hC,HC⟩ := actualDistance_gaussian_budget K hK j hH
  obtain ⟨D,hD,HD⟩ := actualDistance_gaussian_uniform_coefficient (V := V) (j+1) hH
  refine ⟨((j+1:ℕ):ℝ)*C + ((j+1:ℕ):ℝ)^2*D,by positivity,?_⟩
  intro S u hu x χ a F h f A W hh hhH hf hA hW hq
  dsimp only
  intro heval hF
  let n := Module.finrank ℝ V
  let basis := stdOrthonormalBasis ℝ V
  let B := fun t => frozenWordEval (frozenSchwartzAxis (fun i => basis i))
    (PowerSeries.coeff _ t (ShellInverse.inverse S (frozenWordScalarUnit _ u))) a
  let lam := f*h
  let G := realPhaseExp lam 1 * ((lam^(-(n:ℝ)/2):ℝ):ℂ)
  have hG : G ≠ 0 := by
    apply mul_ne_zero
    · exact norm_pos_iff.mp (by rw [norm_realPhaseExp]; norm_num)
    · exact Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos (mul_pos hf hh) _).ne'
  refine distanceInverse_word_error basis S u hu x χ a F h heval (j+1) n (by omega)
    hA hW (mul_pos hf hh) hC hD hq G hG
    (fun t => realPhaseExp f h * ∫ v : V, F (B t) v * gaussianWeight (((f/2:ℝ):ℂ)*Complex.I) v) ?_ ?_
  · intro q hq' _
    have hq1 : q.1 < j+1 := Finset.mem_range.mp (Finset.mem_product.mp hq').1
    have hq2 : q.2 < j+1 := Finset.mem_range.mp (Finset.mem_product.mp hq').2
    have hj := (hF q.2 hq2).2.2 (q.1+q.1) (by omega) 0 hzero
    have H' := HD (F (B q.2)) (hF q.2 hq2).1 (show 0 ≤ A*W^(2*q.2) by positivity)
      hW q.1 hq1 hj hh hhH
    dsimp only at H' ⊢
    refine H'.trans_eq ?_
    rw [show 2*(q.1+q.2) = 2*q.1+2*q.2 by omega,pow_add]
    ring
  · intro t ht
    have H' := HC (F (B t)) (hF t ht).1 (hF t ht).2.1
      (show 0 ≤ A*W^(2*t) by positivity) hW (hF t ht).2.2 hf hh hhH
    dsimp only at H' ⊢
    refine H'.trans_eq ?_
    ring

end
end Falconer
