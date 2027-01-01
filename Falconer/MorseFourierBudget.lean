import Falconer.CompactSchwartzAmplitude
import Falconer.DefiniteMorseIntegral

/-! A fixed compact support converts order-sensitive pointwise amplitude jets
to the exact angular scale used by the Gaussian Fourier-moment remainder. -/

open Set MeasureTheory
open scoped ContDiff FourierTransform SchwartzMap BigOperators Nat

namespace Falconer

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

/-- No derivatives are paid outside a closed common support. -/
theorem integral_norm_deriv_le_compact_budget {f : V → ℂ} (j : ℕ)
    {K : Set V} (hK : IsCompact K) (hS : tsupport f ⊆ K) {C : ℝ}
    (hC : ∀ x ∈ K, ‖iteratedFDeriv ℝ j f x‖ ≤ C) :
    (∫ x : V, ‖iteratedFDeriv ℝ j f x‖) ≤ C * volume.real K := by
  have hzero : ∀ x ∉ K, ‖iteratedFDeriv ℝ j f x‖ = 0 := by
    intro x hx
    apply norm_eq_zero.mpr
    by_contra! hn
    exact hx (hS (tsupport_iteratedFDeriv_subset j (subset_closure hn)))
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hzero]
  letI : IsFiniteMeasure (volume.restrict K) := ⟨by
    rw [Measure.restrict_apply MeasurableSet.univ, univ_inter]
    exact hK.measure_lt_top⟩
  have hle : ∀ᵐ x ∂(volume.restrict K : Measure V), ‖‖iteratedFDeriv ℝ j f x‖‖ ≤ C := by
    filter_upwards [ae_restrict_mem (μ := volume) hK.measurableSet] with x hx
    simpa only [Real.norm_of_nonneg (norm_nonneg _)] using hC x hx
  have hb := norm_integral_le_of_norm_le_const (μ := volume.restrict K) (C := C) hle
  rwa [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _),
    Measure.real_def, Measure.restrict_apply MeasurableSet.univ, univ_inter,
    ← Measure.real_def] at hb

noncomputable def morseFourierConstant (V : Type*) [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    (K : Set V) (k : ℕ) (B : ℝ) : ℝ :=
  let l := Module.finrank ℝ V + 1
  let N := k + l
  2 ^ l * (B * volume.real K * (1 + 2 ^ N * (N + 1))) *
    ∫ ξ : V, (1 + ‖ξ‖) ^ (-(l : ℝ))

/-- Use only derivatives through k + dimension + 1. With compact support
and A ≥ 1 the weighted moment costs exactly that power of A. -/
theorem compact_fourier_moment_le_morse_budget
    {f : V → ℂ} (hf : ContDiff ℝ ∞ f)
    {K : Set V} (hK : IsCompact K) (hS : tsupport f ⊆ K)
    (k : ℕ) {A B : ℝ} (hA : 1 ≤ A) (hB : 0 ≤ B)
    (hJ : ∀ j ≤ k + (Module.finrank ℝ V + 1), ∀ x ∈ K,
      ‖iteratedFDeriv ℝ j f x‖ ≤ B * A ^ j) :
    (∫ ξ : V, ‖ξ‖ ^ k * ‖(𝓕 f) ξ‖) ≤
      morseFourierConstant V K k B * A ^ (k + (Module.finrank ℝ V + 1)) := by
  let l := Module.finrank ℝ V + 1
  let N := k + l
  have hs : HasCompactSupport f := hK.of_isClosed_subset isClosed_closure hS
  let F := compactSchwartzAmplitude f hf hs
  have hF : (F : V → ℂ) = f := rfl
  have hi (j : ℕ) (hj : j ≤ N) :
      (∫ x : V, ‖iteratedFDeriv ℝ j f x‖) ≤ (B * A ^ N) * volume.real K := by
    apply integral_norm_deriv_le_compact_budget j hK hS
    intro x hx
    exact (hJ j hj x hx).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hA hj) hB)
  have hi0 : (∫ x : V, ‖f x‖) ≤ (B * A ^ N) * volume.real K := by
    simpa only [norm_iteratedFDeriv_zero] using hi 0 (Nat.zero_le _)
  have his : (∑ j ∈ Finset.range (N + 1), ∫ x : V, ‖iteratedFDeriv ℝ j f x‖) ≤
      (N + 1 : ℝ) * ((B * A ^ N) * volume.real K) := by
    calc
      _ ≤ ∑ _j ∈ Finset.range (N + 1), (B * A ^ N) * volume.real K :=
        Finset.sum_le_sum fun j hj => hi j (Nat.le_of_lt_succ (Finset.mem_range.mp hj))
      _ = _ := by simp
  have hn : 0 ≤ ∫ ξ : V, (1 + ‖ξ‖) ^ (-(l : ℝ)) :=
    integral_nonneg fun _ => Real.rpow_nonneg (by positivity) _
  have hmoment := schwartz_weighted_moment_derivative_bound_fd F k
  dsimp only at hmoment
  rw [hF] at hmoment
  refine hmoment.trans ?_
  change 2 ^ l * ((∫ x : V, ‖f x‖) + 2 ^ N *
      ∑ j ∈ Finset.range (N + 1), ∫ x : V, ‖iteratedFDeriv ℝ j f x‖) *
      (∫ ξ : V, (1 + ‖ξ‖) ^ (-(l : ℝ))) ≤ _
  calc
    _ ≤ 2 ^ l * (((B * A ^ N) * volume.real K) + 2 ^ N *
      ((N + 1 : ℝ) * ((B * A ^ N) * volume.real K))) *
      (∫ ξ : V, (1 + ‖ξ‖) ^ (-(l : ℝ))) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (add_le_add hi0 (mul_le_mul_of_nonneg_left his (by positivity))) (by positivity)) hn
    _ = _ := by
      change _ = (2 ^ l * (B * volume.real K * (1 + 2 ^ N * (N + 1))) *
        (∫ ξ : V, (1 + ‖ξ‖) ^ (-(l : ℝ)))) * A ^ N
      ring

/-- Apply the compact jet budget to an exactly quadratic inverse chart.
The order n here is the last retained multiplier degree. -/
theorem definite_morse_integral_compact_budget
    (g : V → V) (Dg : V → V →L[ℝ] V) {U : Set V}
    (hU : MeasurableSet U) (hg : InjOn g U)
    (hD : ∀ x ∈ U, HasFDerivWithinAt g (Dg x) U x)
    (phase : V → ℝ) (a F : V → ℂ) (v s freq : ℝ)
    (hphase : ∀ x ∈ U, phase (g x) = v + s * ‖x‖ ^ 2 / 2)
    (hF : ∀ x ∈ U, F x = |(Dg x).det| • a (g x))
    (hF0 : ∀ x ∉ U, F x = 0)
    (hsmooth : ContDiff ℝ ∞ F) {K : Set V} (hK : IsCompact K) (hS : tsupport F ⊆ K)
    (hfreq : freq ≠ 0) (hs : s ≠ 0) (n : ℕ)
    {A B : ℝ} (hA : 1 ≤ A) (hB : 0 ≤ B)
    (hJ : ∀ j ≤ 2 * (n + 1) + (Module.finrank ℝ V + 1), ∀ x ∈ K,
      ‖iteratedFDeriv ℝ j F x‖ ≤ B * A ^ j) :
    let r := -(freq * s) / 2
    let C := ((Real.pi : ℂ) / ((r : ℂ) * Complex.I)) ^ (Module.finrank ℝ V / 2 : ℂ)
    let c := Real.pi ^ 2 / r
    ‖(∫ y in g '' U, a y * realPhaseExp freq (phase y)) -
      realPhaseExp freq v * (C * ∫ ξ : V, (𝓕 F) ξ * imaginaryQuadraticTaylor n c ‖ξ‖)‖ ≤
      (Real.pi / |r|) ^ ((Module.finrank ℝ V : ℝ) / 2) *
        ((Real.pi ^ 2 / |r|) ^ (n + 1) / (n ! : ℝ)) *
          (morseFourierConstant V K (2 * (n + 1)) B *
            A ^ (2 * (n + 1) + (Module.finrank ℝ V + 1))) := by
  dsimp only
  have h := definite_morse_integral_expansion g Dg hU hg hD phase a F v s freq hphase hF hF0
    hsmooth (hK.of_isClosed_subset isClosed_closure hS) hfreq hs n
  refine h.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  have hj := compact_fourier_moment_le_morse_budget hsmooth hK hS (2 * (n + 1)) hA hB hJ
  simpa only [← pow_mul, mul_comm] using hj


end Falconer
