import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

/-! Gaussian spatial energy from the full finite-scale Frostman estimate.
The integer annuli start at radius B⁻¹, so no input below the finest
scale is needed. The Gaussian is overestimated by an exponential
on each unit annulus in the rescaled distance. -/

open Set Metric MeasureTheory
open scoped ENNReal
namespace Falconer
noncomputable section
variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [BorelSpace X]

def gaussianAnnulusCoeff (c s : ℝ) (n : ℕ) : ℝ :=
  Real.exp (c-c*n) * ((n:ℝ)+1)^⌈s⌉₊

theorem gaussianAnnulusCoeff_nonneg (c s : ℝ) (n : ℕ) :
    0 ≤ gaussianAnnulusCoeff c s n := by unfold gaussianAnnulusCoeff; positivity

theorem gaussianAnnulusCoeff_summable {c : ℝ} (hc : 0 < c) (s : ℝ) :
    Summable (gaussianAnnulusCoeff c s) := by
  let k := ⌈s⌉₊
  have h := (summable_nat_add_iff 1).2
    (Real.summable_pow_mul_exp_neg_nat_mul k hc)
  have h' := h.mul_left (Real.exp (2*c))
  apply h'.congr
  intro n
  simp only [gaussianAnnulusCoeff, Nat.cast_add, Nat.cast_one]
  calc
    _ = (Real.exp (2*c) * Real.exp (-c*((n:ℝ)+1))) * ((n:ℝ)+1)^k := by ring
    _ = _ := by rw [← Real.exp_add]; congr 2; ring

/-- Extend the finite-scale bound above radius one with the original
subprobability mass; this introduces no additional Frostman loss. -/
theorem gaussianFrostman_all_large (μ : Measure X) {H K s : ℝ}
    (hH : 1 ≤ H) (hK : 1 ≤ K) (hs : 0 ≤ s) (hμ : μ univ ≤ 1)
    (hF : ∀ x : X, ∀ r : ℝ, H⁻¹ ≤ r → r ≤ 1 →
      μ (closedBall x r) ≤ ENNReal.ofReal (K*r^s)) :
    ∀ x : X, ∀ r : ℝ, H⁻¹ ≤ r → μ (closedBall x r) ≤ ENNReal.ofReal (K*r^s) := by
  intro x r hr
  by_cases hh : r ≤ 1
  · exact hF x r hr hh
  · have hr' : 1 ≤ r := le_of_not_ge hh
    refine (measure_mono (subset_univ _)).trans (hμ.trans ?_)
    rw [← ENNReal.ofReal_one]
    apply ENNReal.ofReal_le_ofReal
    exact one_le_mul_of_one_le_of_one_le hK (Real.one_le_rpow hr' hs)

/-- Exponential majorization on balls indexed by integer annuli.
No finite support assumption is needed. -/
theorem gaussian_kernel_ball_majorant (x y : X) {B c : ℝ} (hB : 0 < B)
    (hc : 0 < c) :
    ENNReal.ofReal (Real.exp (-c*(B*dist x y)^2)) ≤
      ∑' n : ℕ, (closedBall x (((n:ℝ)+1)/B)).indicator
        (fun _ => ENNReal.ofReal (Real.exp (c-c*n))) y := by
  let u := B*dist x y
  let n := ⌊u⌋₊
  have hu : 0 ≤ u := mul_nonneg hB.le dist_nonneg
  have hn : (n:ℝ) ≤ u := Nat.floor_le hu
  have hn' : u < (n:ℝ)+1 := Nat.lt_floor_add_one _
  have hy : y ∈ closedBall x (((n:ℝ)+1)/B) := by
    rw [mem_closedBall, le_div_iff₀ hB, dist_comm]
    exact (by dsimp [u] at hn'; linarith : dist x y * B ≤ (n:ℝ)+1)
  apply le_trans _ (ENNReal.le_tsum n)
  rw [indicator_of_mem hy]
  apply ENNReal.ofReal_le_ofReal
  apply Real.exp_le_exp.mpr
  change -c*u^2 ≤ c-c*n
  nlinarith [sq_nonneg (u-1), mul_nonneg hc.le (show 0 ≤ u^2-u+1 by nlinarith),
    mul_nonneg hc.le (sub_nonneg.mpr hn)]

/-- Inner integral is at most the original Frostman loss times B⁻ˢ
for B in [1,H], with a finite constant depending only on c,s. -/
theorem gaussian_frostman_inner {c s : ℝ} (hc : 0 < c) (hs : 0 ≤ s) :
    ∃ C ≥ (0:ℝ), ∀ (μ : Measure X) {H B K : ℝ},
      1 ≤ B → B ≤ H → 1 ≤ K → μ univ ≤ 1 →
      (∀ x : X, ∀ r : ℝ, H⁻¹ ≤ r → r ≤ 1 →
        μ (closedBall x r) ≤ ENNReal.ofReal (K*r^s)) →
      ∀ x : X, ∫⁻ y, ENNReal.ofReal (Real.exp (-c*(B*dist x y)^2)) ∂μ ≤
        ENNReal.ofReal (C*K*B^(-s)) := by
  let C := ∑' n : ℕ, gaussianAnnulusCoeff c s n
  refine ⟨C,tsum_nonneg (gaussianAnnulusCoeff_nonneg c s),?_⟩
  intro μ H B K hB hBH hK hμ hF x
  have hBp : 0 < B := zero_lt_one.trans_le hB
  have hHp : 0 < H := hBp.trans_le hBH
  have hFall := gaussianFrostman_all_large μ (hB.trans hBH) hK hs hμ hF
  calc
    _ ≤ ∫⁻ y, ∑' n : ℕ, (closedBall x (((n:ℝ)+1)/B)).indicator
        (fun _ => ENNReal.ofReal (Real.exp (c-c*n))) y ∂μ :=
      lintegral_mono (gaussian_kernel_ball_majorant x · hBp hc)
    _ = ∑' n : ℕ, ENNReal.ofReal (Real.exp (c-c*n)) *
        μ (closedBall x (((n:ℝ)+1)/B)) := by
      rw [lintegral_tsum (fun n => (measurable_const.indicator isClosed_closedBall.measurableSet).aemeasurable)]
      simp_rw [lintegral_indicator_const isClosed_closedBall.measurableSet]
    _ ≤ ∑' n : ℕ, ENNReal.ofReal (gaussianAnnulusCoeff c s n) *
        ENNReal.ofReal (K*B^(-s)) := by
      apply ENNReal.tsum_le_tsum
      intro n
      have hrad : H⁻¹ ≤ ((n:ℝ)+1)/B := by
        calc
          H⁻¹ ≤ B⁻¹ := (inv_le_inv₀ hHp hBp).mpr hBH
          _ ≤ ((n:ℝ)+1)/B := by rw [← one_div]; exact div_le_div_of_nonneg_right (by linarith [Nat.cast_nonneg (α:=ℝ) n]) hBp.le
      apply (mul_le_mul_left' (hFall x _ hrad) _).trans
      rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul
        (gaussianAnnulusCoeff_nonneg c s n)]
      apply ENNReal.ofReal_le_ofReal
      rw [Real.div_rpow (by positivity) hBp.le, Real.rpow_neg hBp.le]
      have hpow : ((n:ℝ)+1)^s ≤ ((n:ℝ)+1)^⌈s⌉₊ := by
        rw [← Real.rpow_natCast]
        exact Real.rpow_le_rpow_of_exponent_le (by linarith [Nat.cast_nonneg (α:=ℝ) n]) (Nat.le_ceil s)
      unfold gaussianAnnulusCoeff
      calc
        _ = Real.exp (c-c*n)*K*B^(-s)*((n:ℝ)+1)^s := by rw [div_eq_mul_inv, Real.rpow_neg hBp.le]; ring
        _ ≤ Real.exp (c-c*n)*K*B^(-s)*((n:ℝ)+1)^⌈s⌉₊ :=
          mul_le_mul_of_nonneg_left hpow (by positivity)
        _ = _ := by rw [Real.rpow_neg hBp.le]; ring
    _ = ENNReal.ofReal (C*K*B^(-s)) := by
      rw [ENNReal.tsum_mul_right, ← ENNReal.ofReal_tsum_of_nonneg
        (gaussianAnnulusCoeff_nonneg c s) (gaussianAnnulusCoeff_summable hc s)]
      rw [← ENNReal.ofReal_mul (tsum_nonneg (gaussianAnnulusCoeff_nonneg c s))]
      congr 1
      change C*(K*B^(-s)) = _
      ring

/-- The full product Gaussian integral has the same bound for the
original subprobability measure, not a direction-dependent restriction. -/
theorem gaussian_frostman_double {c s : ℝ} (hc : 0 < c) (hs : 0 ≤ s) :
    ∃ C ≥ (0:ℝ), ∀ (μ : Measure X) {H B K : ℝ},
      1 ≤ B → B ≤ H → 1 ≤ K → μ univ ≤ 1 →
      (∀ x : X, ∀ r : ℝ, H⁻¹ ≤ r → r ≤ 1 →
        μ (closedBall x r) ≤ ENNReal.ofReal (K*r^s)) →
      ∫⁻ x, ∫⁻ y, ENNReal.ofReal (Real.exp (-c*(B*dist x y)^2)) ∂μ ∂μ ≤
        ENNReal.ofReal (C*K*B^(-s)) := by
  obtain ⟨C,hC,h⟩ := gaussian_frostman_inner (X:=X) hc hs
  refine ⟨C,hC,?_⟩
  intro μ H B K hB hBH hK hμ hF
  calc
    _ ≤ ∫⁻ _x, ENNReal.ofReal (C*K*B^(-s)) ∂μ :=
      lintegral_mono (h μ hB hBH hK hμ hF)
    _ = ENNReal.ofReal (C*K*B^(-s)) * μ univ := lintegral_const _
    _ ≤ ENNReal.ofReal (C*K*B^(-s)) := by simpa using mul_le_mul_left' hμ (ENNReal.ofReal (C*K*B^(-s)))


/-- Product-space formulation used after Gaussian Fourier Fubini; the
ambient dimensional factor B^d has exactly exponent d-s. -/
theorem gaussian_frostman_scaled_prod [SecondCountableTopology X]
    {c s d : ℝ} (hc : 0 < c) (hs : 0 ≤ s) :
    ∃ C ≥ (0:ℝ), ∀ (μ : Measure X) [IsFiniteMeasure μ] {H B K : ℝ},
      1 ≤ B → B ≤ H → 1 ≤ K → μ univ ≤ 1 →
      (∀ x : X, ∀ r : ℝ, H⁻¹ ≤ r → r ≤ 1 →
        μ (closedBall x r) ≤ ENNReal.ofReal (K*r^s)) →
      ENNReal.ofReal (B^d) *
       (∫⁻ p : X × X, ENNReal.ofReal (Real.exp (-c*(B*dist p.1 p.2)^2)) ∂μ.prod μ) ≤
        ENNReal.ofReal (C*K*B^(d-s)) := by
  obtain ⟨C,hC,h⟩ := gaussian_frostman_double (X:=X) hc hs
  refine ⟨C,hC,?_⟩
  intro μ _ H B K hB hBH hK hμ hF
  have hBp : 0 < B := zero_lt_one.trans_le hB
  have hm : Measurable (fun p : X × X =>
      ENNReal.ofReal (Real.exp (-c*(B*dist p.1 p.2)^2))) :=
    ENNReal.continuous_ofReal.measurable.comp (Continuous.measurable (by fun_prop))
  rw [lintegral_prod _ hm.aemeasurable]
  refine (mul_le_mul_left' (h μ hB hBH hK hμ hF) _).trans_eq ?_
  rw [← ENNReal.ofReal_mul (by positivity)]
  congr 1
  rw [show d-s = d+(-s) by ring,Real.rpow_add hBp]
  ring


end
end Falconer
