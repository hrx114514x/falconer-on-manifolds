import Falconer.FrozenMorsePullback
import Falconer.MorseMomentBridge
import Mathlib.Data.List.OfFn

open MeasureTheory Set
open scoped ContDiff Nat SchwartzMap FourierTransform BigOperators PowerSeries

namespace Falconer

variable {E V I ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [Fintype I] [Fintype ι]

theorem gaussianDirectionWord_list (b : V → ℂ) (n : ℕ) (v : Fin n → V) :
    gaussianDirectionWord b n v = directionalWord (fun j : V => fun _ => j) (List.ofFn v) b := by
  induction n with
  | zero => simp [gaussianDirectionWord, directionalWord]
  | succ n ih =>
    rw [List.ofFn_succ, gaussianDirectionWord, directionalWord]
    rw [ih (Fin.tail v)]
    rfl

/-- The normalized Gaussian trace coefficient is a frozen word table of
order at most 2j. The scalar Taylor and frequency factors are kept separate. -/
noncomputable def frozenMorseTrace (axis : I → E) (a : V → I → E → ℝ) (k' : E → ℝ)
    (x : E) (basis : OrthonormalBasis ι ℝ V) (j : ℕ) : FrozenWord I :=
  ∑ σ : Fin j → ι,
    freezeDirectionalTable
      (DirectionalWordTable.buildWeighted axis a k'
        (List.ofFn (repeatedBasisDirections basis σ))) x

theorem frozenMorseTrace_order (axis : I → E) (a : V → I → E → ℝ)
    (ha : ∀ v i, ContDiff ℝ ∞ (a v i)) (k' : E → ℝ) (hk' : ContDiff ℝ ∞ k')
    (x : E) (basis : OrthonormalBasis ι ℝ V) (j : ℕ) :
    frozenMorseTrace axis a k' x basis j ∈ frozenWordOrder I (j+j) := by
  unfold frozenMorseTrace
  apply AddSubgroup.sum_mem
  intro σ _
  apply freezeDirectionalTable_order
  simpa only [List.length_ofFn] using
    DirectionalWordTable.buildWeighted_smooth axis a ha hk'
      (List.ofFn (repeatedBasisDirections basis σ))

theorem frozenMorseTrace_zero (axis : I → E) (a : V → I → E → ℝ)
    (k' : E → ℝ) (x : E) (basis : OrthonormalBasis ι ℝ V) :
    frozenMorseTrace axis a k' x basis 0 = algebraMap ℂ (FrozenWord I) (k' x : ℂ) := by
  classical
  haveI : Unique (Fin 0 → ι) := ⟨⟨Fin.elim0⟩, fun f => funext fun i => Fin.elim0 i⟩
  unfold frozenMorseTrace
  rw [Finset.univ_unique, Finset.sum_singleton]
  simp only [List.ofFn_zero, DirectionalWordTable.buildWeighted, freezeDirectionalTable,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  change (Finsupp.single 1 (k' x : ℂ) : FrozenWord I) = _
  rfl

/-- The coefficient ring excludes the physical frequency. The Taylor
factors are folded in, leaving only scalar powers of signed λ⁻¹ outside. -/
noncomputable def frozenMorseSeries (axis : I → E) (a : V → I → E → ℝ)
    (k' : E → ℝ) (x : E) (basis : OrthonormalBasis ι ℝ V) : (FrozenWord I)⟦X⟧ :=
  PowerSeries.mk fun j => algebraMap ℂ (FrozenWord I)
    ((j ! : ℂ)⁻¹ * (-Complex.I / 2) ^ j) * frozenMorseTrace axis a k' x basis j

theorem frozenMorseSeries_order (axis : I → E) (a : V → I → E → ℝ)
    (ha : ∀ v i, ContDiff ℝ ∞ (a v i)) (k' : E → ℝ) (hk' : ContDiff ℝ ∞ k')
    (x : E) (basis : OrthonormalBasis ι ℝ V) (j : ℕ) :
    PowerSeries.coeff (FrozenWord I) j (frozenMorseSeries axis a k' x basis) ∈
      frozenWordOrder I (2*j) := by
  rw [frozenMorseSeries, PowerSeries.coeff_mk, two_mul]
  simpa only [zero_add] using frozenWordOrder_mul
    (frozenWordOrder_scalar (ι := I) ((j ! : ℂ)⁻¹ * (-Complex.I / 2) ^ j))
    (frozenMorseTrace_order axis a ha k' hk' x basis j)

theorem frozenMorseSeries_constant (axis : I → E) (a : V → I → E → ℝ)
    (k' : E → ℝ) (x : E) (basis : OrthonormalBasis ι ℝ V) :
    PowerSeries.constantCoeff (FrozenWord I) (frozenMorseSeries axis a k' x basis) =
      algebraMap ℂ (FrozenWord I) (k' x : ℂ) := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, frozenMorseSeries, PowerSeries.coeff_mk]
  simp [frozenMorseTrace_zero]

/-- The exact frozen Morse series cancels below the truncation order when
applied to a Schwartz symbol, provided its geometrical leading weight is
nonzero. This is algebraic and does not estimate the analytic remainder. -/
theorem frozenMorseSeries_cancel (axis : I → E) (a : V → I → E → ℝ)
    (k' : E → ℝ) (x : E) (basis : OrthonormalBasis ι ℝ V)
    (hk : (k' x : ℂ) ≠ 0) {J n : ℕ} (hn : n < J) (f : 𝓢(E, ℂ)) :
    frozenWordEval (frozenSchwartzAxis axis)
      (PowerSeries.coeff (FrozenWord I) n
        (ShellInverse.jet J (frozenMorseSeries axis a k' x basis) *
          ShellInverse.jet J (ShellInverse.inverse (frozenMorseSeries axis a k' x basis)
            (frozenWordScalarUnit I (Units.mk0 _ hk))))) f = if n = 0 then f else 0 := by
  apply frozenWord_cancel_eval _ _ _ _ hn f
  exact frozenMorseSeries_constant axis a k' x basis

variable [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

/-- Exact result for the polynomial Gaussian multiplier of a smoothly
localized amplitude with the right germ. No global equality of the
Schwartz extension and the uncut transported symbol is needed. -/
theorem gaussian_multiplier_integral_eq_frozenMorseTrace
    (axis : I → E) (basis : OrthonormalBasis ι ℝ V) (Q : V → E) (P : E → V)
    {D : Set E} {U : Set V} (hD : IsOpen D) (hU : IsOpen U) (hzero : (0 : V) ∈ U)
    (hP : ContDiffOn ℝ ∞ P D) (hQ : ContDiffOn ℝ ∞ Q U)
    (hPU : MapsTo P D U) (hQD : MapsTo Q U D) (hinv : ∀ v ∈ U, P (Q v) = v)
    (a : V → I → E → ℝ) (ha : ∀ v i, ContDiff ℝ ∞ (a v i))
    (hA : ∀ j, EqOn (fun u => fderiv ℝ Q (P u) j)
      (fun u => ∑ i, a j i u • axis i) D)
    (k : V → ℝ) (hk : ContDiffOn ℝ ∞ k U)
    (k' : E → ℝ) (hk' : ContDiff ℝ ∞ k') (hweight : EqOn (k ∘ P) k' D)
    (b : 𝓢(E, ℂ)) (amp : 𝓢(V, ℂ))
    (hamp : EqOn amp (fun v => k v • b (Q v)) U)
    (n : ℕ) {lam : ℝ} (hlam : lam ≠ 0) :
    (∫ ξ : V, (𝓕 (amp : V → ℂ)) ξ * imaginaryQuadraticTaylor n
      (Real.pi ^ 2 / (lam / 2)) ‖ξ‖) =
      ∑ j ∈ Finset.range (n + 1), ((j ! : ℂ)⁻¹ * (-Complex.I / (2 * (lam : ℂ))) ^ j) *
        (frozenWordEval (frozenSchwartzAxis axis)
          (frozenMorseTrace axis a k' (Q 0) basis j) b) (Q 0) := by
  classical
  rw [gaussian_multiplier_integral_eq_words amp basis n hlam]
  apply Finset.sum_congr rfl
  intro j _
  congr 1
  unfold frozenMorseTrace
  simp only [map_sum, LinearMap.sum_apply]
  rw [← SchwartzMap.delta_apply ℂ ℂ (Q 0), map_sum]
  simp only [SchwartzMap.delta_apply]
  apply Finset.sum_congr rfl
  intro σ _
  rw [gaussianDirectionWord_list, EqOn_directionalWord _ _ hU hamp hzero]
  exact frozenMorse_weighted_word axis id Q P hD hU hzero hP hQ hPU hQD hinv
    a ha hA k hk k' hk' hweight _ b

end Falconer
