import Mathlib
import Falconer.ShellScales
import Falconer.FrozenWordInverse
import Falconer.MorseFourierBudget
import Falconer.ActualNearCapExpansion

/-! Finite inverse insertion error, with the contraction factor retained explicitly. -/
namespace Falconer
open scoped BigOperators Nat PowerSeries ContDiff InnerProductSpace Topology
noncomputable section

/-- Sum the coefficient-level and analytic errors of a finite inverse insertion.
The target is the constant coefficient when the order is positive, and zero
when the truncation is empty. No division by an amplitude is needed. -/
theorem finiteInverseInsertion_error
    (J d : ℕ) (q W A C D : ℝ)
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hW : 1 ≤ W)
    (hA : 0 ≤ A) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (I : ℕ → ℂ) (P : ℕ × ℕ → ℂ) (target : ℂ)
    (hterm : ∀ j < J, ‖I j - ∑ s ∈ Finset.range J, P (s,j)‖ ≤
      C * A * q^(J+j) * W^(d+2))
    (hcoef : ∀ p ∈ Finset.range J ×ˢ Finset.range J, J ≤ p.1+p.2 →
      ‖P p‖ ≤ D * A * q^(p.1+p.2))
    (hcancel : ∑ p ∈ (Finset.range J ×ˢ Finset.range J).filter
      (fun p => p.1+p.2 < J), P p = target) :
    ‖(∑ j ∈ Finset.range J, I j) - target‖ ≤
      ((J:ℝ)*C + (J:ℝ)^2*D) * A * q^J * W^(d+2) := by
  classical
  let S := Finset.range J ×ˢ Finset.range J
  let H := S.filter (fun p => ¬ p.1+p.2 < J)
  have hs : (∑ j ∈ Finset.range J, ∑ s ∈ Finset.range J, P (s,j)) = ∑ p ∈ S, P p := by
    rw [Finset.sum_comm]
    simp only [S, Finset.sum_product]
  have hsplit : (∑ p ∈ S, P p) = target + ∑ p ∈ H, P p := by
    rw [← hcancel]
    exact (Finset.sum_filter_add_sum_filter_not S (fun p => p.1+p.2 < J) P).symm
  have heq : (∑ j ∈ Finset.range J, I j) - target =
      (∑ j ∈ Finset.range J, (I j - ∑ s ∈ Finset.range J, P (s,j))) + ∑ p ∈ H, P p := by
    rw [Finset.sum_sub_distrib, hs, hsplit]
    ring
  have hqJ := pow_nonneg hq0 J
  have hWpow : 1 ≤ W^(d+2) := one_le_pow₀ hW
  have haerror : ‖∑ j ∈ Finset.range J, (I j - ∑ s ∈ Finset.range J, P (s,j))‖ ≤
      (J:ℝ) * (C*A*q^J*W^(d+2)) := by
    apply (norm_sum_le _ _).trans
    calc
      _ ≤ ∑ j ∈ Finset.range J, (C*A*q^J*W^(d+2)) := by
        apply Finset.sum_le_sum
        intro j hj
        apply (hterm j (Finset.mem_range.mp hj)).trans
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact pow_le_pow_of_le_one hq0 hq1 (by omega)
      _ = _ := by simp [nsmul_eq_mul]
  have hper : ∀ p ∈ H, ‖P p‖ ≤ D*A*q^J := by
    intro p hp
    have hp' := Finset.mem_filter.mp hp
    refine (hcoef p hp'.1 (Nat.le_of_not_gt hp'.2)).trans ?_
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact pow_le_pow_of_le_one hq0 hq1 (Nat.le_of_not_gt hp'.2)
  have hHcard : H.card ≤ J*J := by
    calc
      _ ≤ S.card := Finset.card_le_card (Finset.filter_subset _ _)
      _ = _ := by simp [S]
  have hhigh : ‖∑ p ∈ H, P p‖ ≤ (J:ℝ)^2 * (D*A*q^J) := by
    apply (norm_sum_le _ _).trans
    calc
      _ ≤ ∑ p ∈ H, (D*A*q^J) := Finset.sum_le_sum hper
      _ = (H.card:ℝ)*(D*A*q^J) := by simp [nsmul_eq_mul]
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact_mod_cast (show H.card ≤ J^2 by simpa [pow_two] using hHcard)
  rw [heq]
  calc
    _ ≤ _ := norm_add_le _ _
    _ ≤ (J:ℝ)*(C*A*q^J*W^(d+2)) + (J:ℝ)^2*(D*A*q^J) := add_le_add haerror hhigh
    _ ≤ (J:ℝ)*(C*A*q^J*W^(d+2)) + ((J:ℝ)^2*(D*A*q^J))*W^(d+2) := by
      apply add_le_add_left
      exact le_mul_of_one_le_right (by positivity) hWpow
    _ = _ := by ring


/-- Convert exact anti-diagonal cancellation of the operator coefficients
to the weighted low-order part used in the error estimate. -/
theorem inverseInsertion_low_cancel (J : ℕ) (z : ℂ)
    (M : ℕ × ℕ → ℂ) (a : ℂ)
    (hc : ∀ n < J, (∑ p ∈ Finset.antidiagonal n, M p) = if n = 0 then a else 0) :
    (∑ p ∈ (Finset.range J ×ˢ Finset.range J).filter
      (fun p => p.1+p.2 < J), z^(p.1+p.2) * M p) =
      if 0 < J then a else 0 := by
  classical
  let S := (Finset.range J ×ˢ Finset.range J).filter (fun p => p.1+p.2 < J)
  have hmap : ∀ p ∈ S, p.1+p.2 ∈ Finset.range J := by
    intro p hp
    exact Finset.mem_range.mpr (Finset.mem_filter.mp hp).2
  change (∑ p ∈ S, z^(p.1+p.2) * M p) = _
  rw [← Finset.sum_fiberwise_of_maps_to hmap]
  have hf : ∀ n < J, S.filter (fun p => p.1+p.2 = n) = Finset.antidiagonal n := by
    intro n hn
    ext p
    simp only [S,Finset.mem_filter,Finset.mem_product,Finset.mem_range,Finset.mem_antidiagonal]
    omega
  calc
    _ = ∑ n ∈ Finset.range J, z^n * (if n = 0 then a else 0) := by
      apply Finset.sum_congr rfl
      intro n hn
      have hn' := Finset.mem_range.mp hn
      rw [hf n hn', ← hc n hn', Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro p hp
      rw [Finset.mem_antidiagonal.mp hp]
    _ = _ := by
      by_cases hJ : 0 < J
      · rw [if_pos hJ,Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr hJ)]
        · simp
        · intro b hb hb0
          simp [hb0]
      · have he : J=0 := by omega
        simp [he]

/-- A weighted coefficient of size proportional to the combined derivative
order is bounded by the corresponding contraction power. -/
theorem inverseInsertion_weighted_coeff {freq W A D : ℝ}
    (hf : 0 < freq) (_hW : 0 ≤ W) {m : ℕ} {v : ℂ}
    (hv : ‖v‖ ≤ D*A*W^(2*m)) :
    ‖((freq⁻¹ : ℝ) : ℂ)^m * v‖ ≤ D*A*(W^2/freq)^m := by
  rw [norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hf)]
  calc
    _ ≤ freq⁻¹^m * (D*A*W^(2*m)) := mul_le_mul_of_nonneg_left hv (by positivity)
    _ = _ := by rw [pow_mul,div_pow,inv_pow]; ring

/-- Normalized errors can absorb any fixed polynomial loss at the shell scales. -/
theorem inverseInsertion_shell_gain {R q δ K T W A M : ℝ} (J d : ℕ)
    (hR : 1 ≤ R) (hq : 0 ≤ q) (hcontract : q ≤ R^(-δ))
    (hbudget : K+T ≤ δ*(J:ℝ))
    (hA : 0 ≤ A) (hM : 0 ≤ M)
    (hW : W^(d+2) ≤ R^K) :
    M*A*q^J*W^(d+2) ≤ M*A*R^(-T) := by
  calc
    _ ≤ M*A*q^J*R^K := mul_le_mul_of_nonneg_left hW (by positivity)
    _ = M*A*(q^J*R^K) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (shell_remainder_absorbs_polynomial hR hq hcontract J hbudget) (by positivity)


/-- A scalar additive evaluation (for example, evaluation of a composed
frozen differential operator on a fixed Schwartz symbol at a fixed point)
carries left-inverse cancellation to the anti-diagonal hypothesis. -/
theorem inverseInsertion_antidiagonal_cancel {R : Type*} [Ring R]
    (L : R⟦X⟧) (u : Rˣ) (hu : PowerSeries.constantCoeff R L = u)
    (eval : R →+ ℂ) (J n : ℕ) (hn : n < J) :
    (∑ p ∈ Finset.antidiagonal n, eval (PowerSeries.coeff R p.1 L *
      PowerSeries.coeff R p.2 (ShellInverse.inverse L u))) =
      if n = 0 then eval 1 else 0 := by
  rw [← map_sum, ← PowerSeries.coeff_mul, ← ShellInverse.coeff_jet_mul_jet_of_lt J _ _ hn,
    ShellInverse.coeff_cancel_of_lt L u hu hn]
  split_ifs <;> simp

/-- Scalar functional on a frozen word ring induced by application to a
fixed symbol followed by an additive functional on that symbol space. -/
noncomputable def inverseInsertion_frozenEval {I M : Type*}
    [AddCommMonoid M] [Module ℂ M] (D : I → Module.End ℂ M)
    (f : M) (functional : M →+ ℂ) : FrozenWord I →+ ℂ where
  toFun a := functional (frozenWordEval D a f)
  map_zero' := by simp
  map_add' a b := by simp

theorem inverseInsertion_frozen_antidiagonal_cancel {I M : Type*}
    [AddCommMonoid M] [Module ℂ M] (D : I → Module.End ℂ M)
    (f : M) (functional : M →+ ℂ) (L : (FrozenWord I)⟦X⟧) (u : (FrozenWord I)ˣ)
    (hu : PowerSeries.constantCoeff (FrozenWord I) L = u)
    (J n : ℕ) (hn : n < J) :
    (∑ p ∈ Finset.antidiagonal n, functional (frozenWordEval D
      (PowerSeries.coeff (FrozenWord I) p.1 L)
      (frozenWordEval D (PowerSeries.coeff (FrozenWord I) p.2
        (ShellInverse.inverse L u)) f))) = if n = 0 then functional f else 0 := by
  simpa only [inverseInsertion_frozenEval,AddMonoidHom.coe_mk,ZeroHom.coe_mk,
    frozenWordEval_mul_apply,map_one,Module.End.one_apply] using
    inverseInsertion_antidiagonal_cancel L u hu (inverseInsertion_frozenEval D f functional) J n hn

section Cap
open MeasureTheory

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

theorem inverseInsertion_morseFourierConstant_mul (K : Set V) (n : ℕ) (b c : ℝ) :
    morseFourierConstant V K n (b*c) = c * morseFourierConstant V K n b := by
  unfold morseFourierConstant
  dsimp only
  ring

/-- The actual cap remainder budget, divided by its positive Gaussian
prefactor and weighted by the inverse frequency of term j. The amplitude
budget is A W^(2j). This is the numerical normalization of the remainder
in actualNear_gaussian_word_expansion; no uniform upper bound on freq is
needed. -/
theorem inverseInsertion_cap_normalized_bound (K : Set V) (n j : ℕ)
    {A W freq e : ℝ} (hA : 0 ≤ A) (hW : 1 ≤ W) (hf : 0 < freq)
    (he : e ≤ (Real.pi / |freq/2|)^((Module.finrank ℝ V:ℝ)/2) *
      ((Real.pi^2 / |freq/2|)^(n+1)/(Nat.factorial n : ℝ)) *
      (morseFourierConstant V K (2*(n+1)) (A*W^(2*j)) *
       W^(2*(n+1)+(Module.finrank ℝ V+1)))) :
    freq⁻¹^j * (e / (Real.pi / |freq/2|)^((Module.finrank ℝ V:ℝ)/2)) ≤
      ((2*Real.pi^2)^(n+1)/(Nat.factorial n : ℝ) *
        morseFourierConstant V K (2*(n+1)) 1) * A *
      (W^2/freq)^(n+1+j) * W^(Module.finrank ℝ V+2) := by
  let d := Module.finrank ℝ V
  let G := (Real.pi / |freq/2|)^((d:ℝ)/2)
  have hG : 0 < G := by dsimp [G]; positivity
  have hW0 : 0 ≤ W := by linarith
  have hC : 0 ≤ morseFourierConstant V K (2*(n+1)) 1 := by
    unfold morseFourierConstant
    dsimp only
    exact mul_nonneg (by positivity)
      (integral_nonneg fun _ => Real.rpow_nonneg (by positivity) _)
  have hlin : morseFourierConstant V K (2*(n+1)) (A*W^(2*j)) =
      (A*W^(2*j)) * morseFourierConstant V K (2*(n+1)) 1 := by
    simpa only [one_mul] using
      inverseInsertion_morseFourierConstant_mul K (2*(n+1)) 1 (A*W^(2*j))
  have habs : Real.pi^2 / |freq/2| = (2*Real.pi^2)/freq := by
    rw [abs_of_pos (by positivity : 0 < freq/2)]
    ring
  calc
    _ ≤ freq⁻¹^j * ((G * ((Real.pi^2 / |freq/2|)^(n+1)/(Nat.factorial n : ℝ)) *
      (morseFourierConstant V K (2*(n+1)) (A*W^(2*j)) *
         W^(2*(n+1)+(d+1)))) / G) := by
          apply mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right he hG.le) (by positivity)
    _ = ((2*Real.pi^2)^(n+1)/(Nat.factorial n : ℝ) * morseFourierConstant V K (2*(n+1)) 1) *
        A * (W^2/freq)^(n+1+j)*W^(d+1) := by
      rw [habs,hlin]
      simp only [div_pow,pow_add,pow_mul,inv_pow]
      field_simp [hG.ne',hf.ne',ne_of_gt (pow_pos hf n)]
      ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact pow_le_pow_right₀ hW (by omega)


/-- Complete scalar assembly for the genuine positive-frequency cap:
one normalized analytic cap expansion per inverse coefficient, exact
low-order cancellation, and the combined-order coefficient estimates.
The prefactor G can include the unit complex stationary phase. -/
theorem inverseInsertion_actual_cap_error (K : Set V) (n : ℕ)
    {A W freq D : ℝ} (hA : 0 ≤ A) (hW : 1 ≤ W) (hf : 0 < freq) (hD : 0 ≤ D)
    (hq : W^2/freq ≤ 1) (G : ℂ)
    (hG : ‖G‖ = (Real.pi / |freq/2|)^((Module.finrank ℝ V:ℝ)/2))
    (I : ℕ → ℂ) (M : ℕ × ℕ → ℂ) (a : ℂ)
    (hc : ∀ m < n+1, (∑ p ∈ Finset.antidiagonal m, M p) = if m = 0 then a else 0)
    (hcoef : ∀ p ∈ Finset.range (n+1) ×ˢ Finset.range (n+1), n+1 ≤ p.1+p.2 →
      ‖M p‖ ≤ D*A*W^(2*(p.1+p.2)))
    (hexp : ∀ j < n+1, ‖I j - G * ∑ s ∈ Finset.range (n+1),
      ((freq⁻¹:ℝ):ℂ)^s * M (s,j)‖ ≤
      (Real.pi / |freq/2|)^((Module.finrank ℝ V:ℝ)/2) *
      ((Real.pi^2 / |freq/2|)^(n+1)/(Nat.factorial n : ℝ)) *
      (morseFourierConstant V K (2*(n+1)) (A*W^(2*j)) *
       W^(2*(n+1)+(Module.finrank ℝ V+1)))) :
    let C := (2*Real.pi^2)^(n+1)/(Nat.factorial n : ℝ) *
        morseFourierConstant V K (2*(n+1)) 1
    ‖(∑ j ∈ Finset.range (n+1), ((freq⁻¹:ℝ):ℂ)^j * (I j/G)) - a‖ ≤
      (((n+1:ℕ):ℝ)*C + ((n+1:ℕ):ℝ)^2*D)*A*
      (W^2/freq)^(n+1)*W^(Module.finrank ℝ V+2) := by
  dsimp only
  let z : ℂ := (freq⁻¹:ℝ)
  have hGp : 0 < ‖G‖ := by rw [hG]; positivity
  have hGn : G ≠ 0 := norm_pos_iff.mp hGp
  have hC : 0 ≤ morseFourierConstant V K (2*(n+1)) 1 := by
    unfold morseFourierConstant
    dsimp only
    exact mul_nonneg (by positivity)
      (integral_nonneg fun _ => Real.rpow_nonneg (by positivity) _)
  refine finiteInverseInsertion_error (n+1) (Module.finrank ℝ V) (W^2/freq) W A _ D
    (by positivity) hq hW hA (by positivity) hD
    (fun j => z^j*(I j/G)) (fun p => z^(p.1+p.2)*M p) a ?_ ?_ ?_
  · intro j hj
    have heq : z^j*(I j/G) - ∑ s ∈ Finset.range (n+1), z^(s+j)*M (s,j) =
      z^j*((I j-G*∑ s ∈ Finset.range (n+1), z^s*M (s,j))/G) := by
      rw [sub_div,mul_div_cancel_left₀ _ hGn,mul_sub]
      congr 1
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro s hs
      rw [pow_add]
      ring
    rw [heq,norm_mul,norm_pow,norm_div,hG]
    dsimp [z]
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hf)]
    exact inverseInsertion_cap_normalized_bound K n j hA hW hf (hexp j hj)
  · intro p hp hs
    exact inverseInsertion_weighted_coeff hf (by linarith) (hcoef p hp hs)
  · simpa only [Nat.succ_pos',if_pos] using
      inverseInsertion_low_cancel (n+1) z M a hc


/-- Actual Gaussian cap fibers with their true stationary coefficients.
The remaining hypotheses are precisely coefficient cancellation and the
uniform composed-word estimates, not an assumed analytic expansion. -/
theorem inverseInsertion_actual_fiber_error {ι : Type*} [Fintype ι]
    (K : Set V) (hK : IsCompact K) (basis : OrthonormalBasis ι ℝ V) (n : ℕ)
    {A W freq D c : ℝ} (hA : 0 ≤ A) (hW : 1 ≤ W) (hf : 0 < freq) (hD : 0 ≤ D)
    (hq : W^2/freq ≤ 1) (I : ℕ → ℂ) (F : ℕ → V → ℂ) (a : ℂ)
    (hF : ∀ j < n+1, ContDiff ℝ ∞ (F j))
    (hS : ∀ j < n+1, tsupport (F j) ⊆ K)
    (hjet : ∀ j < n+1, ∀ k ≤ 2*(n+1)+(Module.finrank ℝ V+1), ∀ x ∈ K,
      ‖iteratedFDeriv ℝ k (F j) x‖ ≤ (A*W^(2*j))*W^k)
    (hI : ∀ j < n+1, I j = realPhaseExp freq c * ∫ x : V, F j x *
      gaussianWeight (((freq/2:ℝ):ℂ)*Complex.I) x)
    (M : ℕ × ℕ → ℂ)
    (hM : ∀ p, M p = ((Nat.factorial p.1 : ℂ)⁻¹ * (-Complex.I/2)^p.1) *
      ∑ σ : Fin p.1 → ι, gaussianDirectionWord (F p.2) (p.1+p.1)
        (repeatedBasisDirections basis σ) 0)
    (hc : ∀ m < n+1, (∑ p ∈ Finset.antidiagonal m, M p) = if m = 0 then a else 0)
    (hcoef : ∀ p ∈ Finset.range (n+1) ×ˢ Finset.range (n+1), n+1 ≤ p.1+p.2 →
      ‖M p‖ ≤ D*A*W^(2*(p.1+p.2))) :
    let G := realPhaseExp freq c * ((Real.pi:ℂ) / (((freq/2:ℝ):ℂ)*Complex.I)) ^
          (Module.finrank ℝ V / 2 : ℂ)
    let C := (2*Real.pi^2)^(n+1)/(Nat.factorial n : ℝ) *
        morseFourierConstant V K (2*(n+1)) 1
    ‖(∑ j ∈ Finset.range (n+1), ((freq⁻¹:ℝ):ℂ)^j * (I j/G)) - a‖ ≤
      (((n+1:ℕ):ℝ)*C + ((n+1:ℕ):ℝ)^2*D)*A*
      (W^2/freq)^(n+1)*W^(Module.finrank ℝ V+2) := by
  dsimp only
  let G := realPhaseExp freq c * ((Real.pi:ℂ) / (((freq/2:ℝ):ℂ)*Complex.I)) ^
          (Module.finrank ℝ V / 2 : ℂ)
  have hG : ‖G‖ = (Real.pi / |freq/2|)^((Module.finrank ℝ V:ℝ)/2) := by
    change ‖realPhaseExp freq c * _‖ = _
    rw [norm_mul,norm_realPhaseExp,one_mul,gaussian_kernel_prefactor_norm]
  apply inverseInsertion_actual_cap_error K n hA hW hf hD hq G hG I M a hc hcoef
  intro j hj
  have h := actualNear_gaussian_word_expansion (ι := ι) (E := V) (I j) (F j) c freq freq hf.ne'
    (hI j hj) (hF j hj) hK (hS j hj) n basis hW (by positivity : 0 ≤ A*W^(2*j))
    (hjet j hj)
  dsimp only at h
  have heq : (∑ s ∈ Finset.range (n+1), ((freq⁻¹:ℝ):ℂ)^s * M (s,j)) =
      ∑ s ∈ Finset.range (n+1),
      ((Nat.factorial s : ℂ)⁻¹ * (-Complex.I / (2 * (freq:ℂ)))^s) *
      ∑ σ : Fin s → ι, gaussianDirectionWord (F j) (s+s)
        (repeatedBasisDirections basis σ) 0 := by
    apply Finset.sum_congr rfl
    intro s hs
    rw [hM]
    dsimp only
    rw [show -Complex.I/(2*(freq:ℂ)) = (↑freq⁻¹:ℂ)*(-Complex.I/2) by
      rw [Complex.ofReal_inv]
      field_simp [show (freq:ℂ) ≠ 0 from Complex.ofReal_ne_zero.mpr hf.ne']
      ; ring, mul_pow]
    ring
  rw [heq]
  simpa only [G,mul_assoc] using h

end Cap

end
end Falconer
