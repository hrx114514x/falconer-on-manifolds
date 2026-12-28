import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction

/-!
# Dyadic estimates for the Falconer manuscript

This file formalizes summability consequences of dyadic estimates. In particular the
critical high-frequency weighted integral is finite given its stated shell mass bound.
The manuscript must still prove the shell estimates and identify the weighted
Fourier integral with the geometric energy; neither is assumed as a global axiom.
-/

open MeasureTheory
open scoped ENNReal BoundedContinuousFunction

namespace Falconer

private theorem rpow_nat_pow {x : ℝ} (hx : 0 ≤ x) (b : ℝ) (n : ℕ) :
    (x ^ n) ^ b = (x ^ b) ^ n := by
  rw [← Real.rpow_natCast_mul hx, mul_comm, Real.rpow_mul_natCast hx]

private theorem summable_dyadic_geom (C : ℝ) {a : ℝ} (ha : a < 0) :
    Summable (fun n : ℕ => C * ((2 : ℝ) ^ a) ^ n) := by
  exact (summable_geometric_of_lt_one (Real.rpow_nonneg (by norm_num) _)
    (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) ha)).mul_left _

/-- A decreasing geometric ENNReal shell bound has finite sum. -/
theorem dyadic_tsum_lt_top_of_le {a C : ℝ} (ha : a < 0) (hC : 0 ≤ C)
    {b : ℕ → ℝ≥0∞}
    (hb : ∀ n, b n ≤ ENNReal.ofReal (C * ((2 : ℝ) ^ a) ^ n)) :
    (∑' n, b n) < ∞ := by
  calc
    (∑' n, b n) ≤ ∑' n : ℕ, ENNReal.ofReal (C * ((2 : ℝ) ^ a) ^ n) :=
      ENNReal.tsum_le_tsum hb
    _ = ENNReal.ofReal (∑' n : ℕ, C * ((2 : ℝ) ^ a) ^ n) :=
      (ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity)
        (summable_dyadic_geom C ha)).symm
    _ < ∞ := ENNReal.ofReal_lt_top

/-- Disjoint dyadic bands for an arbitrary real frequency radius. -/
def dyadicBand {X : Type*} (radius : X → ℝ) (n : ℕ) : Set X :=
  {x | (2 : ℝ) ^ n ≤ radius x ∧ radius x < (2 : ℝ) ^ (n + 1)}

theorem iUnion_dyadicBand {X : Type*} (radius : X → ℝ) :
    (⋃ n, dyadicBand radius n) = {x | 1 ≤ radius x} := by
  ext x
  simp only [Set.mem_iUnion, Set.mem_setOf_eq, dyadicBand]
  constructor
  · rintro ⟨n, hn, _⟩
    exact (one_le_pow₀ (by norm_num) : (1 : ℝ) ≤ 2 ^ n).trans hn
  · intro hx
    have hex : ∃ n : ℕ, radius x < (2 : ℝ) ^ n := by
      obtain ⟨n, hn⟩ := exists_nat_gt (radius x)
      exact ⟨n, hn.trans_le (by exact_mod_cast (Nat.lt_two_pow_self (n := n)).le)⟩
    have hnz : Nat.find hex ≠ 0 := by
      intro he
      have hspec := Nat.find_spec hex
      rw [he, pow_zero] at hspec
      exact (not_lt_of_ge hx) hspec
    obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero hnz
    refine ⟨n, le_of_not_gt (Nat.find_min hex ?_), ?_⟩
    · rw [hn]
      exact Nat.lt_succ_self n
    · rw [← Nat.succ_eq_add_one, ← hn]
      exact Nat.find_spec hex

/-- Critical-case tail estimate: when the unweighted mass of band n is at most
C (2^b)^n, weighting by r^(t-1) gives finite mass for r ≥ 1 if t < 1 and
b + t < 1. In the Fourier application radius is absolute value and f is the squared
Fourier magnitude. -/
theorem dyadic_weighted_tail_lt_top {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (radius : X → ℝ) (hρ : Measurable radius)
    (f : X → ℝ≥0∞) (hf : Measurable f)
    {b t C : ℝ} (ht : t < 1) (hbt : b + t < 1) (hC : 0 ≤ C)
    (hshell : ∀ n, (∫⁻ x in dyadicBand radius n, f x ∂μ) ≤
      ENNReal.ofReal (C * ((2 : ℝ) ^ b) ^ n)) :
    (∫⁻ x in {x | 1 ≤ radius x}, ENNReal.ofReal (radius x ^ (t - 1)) * f x ∂μ) < ∞ := by
  rw [← iUnion_dyadicBand]
  refine (lintegral_iUnion_le _ _).trans_lt
    (dyadic_tsum_lt_top_of_le (a := b + t - 1) (by linarith) hC ?_)
  intro n
  calc
    (∫⁻ x in dyadicBand radius n, ENNReal.ofReal (radius x ^ (t - 1)) * f x ∂μ) ≤
        ∫⁻ x in dyadicBand radius n,
          ENNReal.ofReal (((2 : ℝ) ^ n) ^ (t - 1)) * f x ∂μ := by
      apply lintegral_mono_ae
      have hm : MeasurableSet (dyadicBand radius n) :=
        (measurableSet_le measurable_const hρ).inter (measurableSet_lt hρ measurable_const)
      filter_upwards [ae_restrict_mem (μ := μ) hm] with x hx
      exact mul_le_mul_right' (ENNReal.ofReal_le_ofReal
        (Real.rpow_le_rpow_of_nonpos (by positivity) hx.1 (by linarith))) _
    _ = ENNReal.ofReal (((2 : ℝ) ^ n) ^ (t - 1)) *
        (∫⁻ x in dyadicBand radius n, f x ∂μ) := lintegral_const_mul _ hf
    _ ≤ ENNReal.ofReal (((2 : ℝ) ^ n) ^ (t - 1)) *
        ENNReal.ofReal (C * ((2 : ℝ) ^ b) ^ n) := mul_le_mul_left' (hshell n) _
    _ = ENNReal.ofReal (C * ((2 : ℝ) ^ (b + t - 1)) ^ n) := by
      rw [← ENNReal.ofReal_mul (by positivity), rpow_nat_pow (by norm_num)]
      have h : b + t - 1 = (t - 1) + b := by ring
      rw [h, Real.rpow_add (by norm_num : (0 : ℝ) < 2), mul_pow]
      ring_nf

/-- Interpolation of the manuscript's L¹ error decay and L∞ error growth.
The interpolated geometric exponent is θ - c. -/
theorem dyadic_interpolation_bound (n : ℕ) {A B c θ u v : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hθ : 0 ≤ θ) (hθ' : θ ≤ 1)
    (hu' : u ≤ A * ((2 : ℝ) ^ (-c)) ^ n)
    (hv' : v ≤ B * ((2 : ℝ) ^ (1 - c)) ^ n) :
    u ^ (1 - θ) * v ^ θ ≤
      (A ^ (1 - θ) * B ^ θ) * ((2 : ℝ) ^ (θ - c)) ^ n := by
  calc
    _ ≤ (A * ((2 : ℝ) ^ (-c)) ^ n) ^ (1 - θ) *
        (B * ((2 : ℝ) ^ (1 - c)) ^ n) ^ θ :=
      mul_le_mul (Real.rpow_le_rpow hu hu' (by linarith))
        (Real.rpow_le_rpow hv hv' hθ) (Real.rpow_nonneg hv _) (by positivity)
    _ = _ := by
      rw [Real.mul_rpow hA (by positivity), Real.mul_rpow hB (by positivity)]
      rw [rpow_nat_pow (by positivity), rpow_nat_pow (by positivity)]
      rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
        ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      have he : θ - c = (-c) * (1 - θ) + (1 - c) * θ := by ring
      rw [he, Real.rpow_add (by norm_num : (0 : ℝ) < 2), mul_pow]
      ring_nf

/-- Banach-valued pieces sum if the approximants decay geometrically and the
interpolation error has exponent θ - c < 0. In the manuscript this can be
applied to local Lᵖ pieces once their norm estimates have been proved separately. -/
theorem summable_dyadic_approximations {V : Type*} [NormedAddCommGroup V]
    [CompleteSpace V] (target approx : ℕ → V) (u v : ℕ → ℝ)
    {A B K c θ γ : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hθ : 0 ≤ θ) (hθ' : θ ≤ 1) (hθc : θ < c) (hγ : 0 < γ)
    (hu : ∀ n, 0 ≤ u n) (hv : ∀ n, 0 ≤ v n)
    (hu' : ∀ n, u n ≤ A * ((2 : ℝ) ^ (-c)) ^ n)
    (hv' : ∀ n, v n ≤ B * ((2 : ℝ) ^ (1 - c)) ^ n)
    (happrox : ∀ n, ‖approx n‖ ≤ K * ((2 : ℝ) ^ (-γ / 2)) ^ n)
    (herr : ∀ n, ‖target n - approx n‖ ≤ u n ^ (1 - θ) * v n ^ θ) :
    Summable target := by
  apply Summable.of_norm_bounded _
    ((summable_dyadic_geom K (by linarith : -γ / 2 < 0)).add
      (summable_dyadic_geom (A ^ (1 - θ) * B ^ θ) (by linarith : θ - c < 0)))
  intro n
  calc
    ‖target n‖ = ‖target n - approx n + approx n‖ := by rw [sub_add_cancel]
    _ ≤ ‖approx n‖ + ‖target n - approx n‖ :=
      (norm_add_le _ _).trans_eq (add_comm _ _)
    _ ≤ _ := add_le_add (happrox n) ((herr n).trans
      (dyadic_interpolation_bound n hA hB (hu n) (hv n) hθ hθ' (hu' n) (hv' n)))

/-- The actual L¹/L∞ interpolation inequality used in the dyadic argument. Here u
and v are (finite) upper bounds for the L¹ and L∞ seminorms, respectively. -/
theorem eLpNorm_le_interpolate_one_top {X V : Type*} [MeasurableSpace X]
    [NormedAddCommGroup V] (μ : Measure X) (f : X → V) (p : NNReal)
    (hp : 1 ≤ p) {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hl1 : eLpNorm f 1 μ ≤ ENNReal.ofReal u)
    (hlTop : eLpNorm f ∞ μ ≤ ENNReal.ofReal v) :
    eLpNorm f (p : ℝ≥0∞) μ ≤ ENNReal.ofReal
      (u ^ (1 / (p : ℝ)) * v ^ (1 - 1 / (p : ℝ))) := by
  have hpR : (1 : ℝ) ≤ p := by exact_mod_cast hp
  have hp0 : 0 < (p : ℝ) := by linarith
  have hpne : p ≠ 0 := by exact_mod_cast hp0.ne'
  have hinv : 0 ≤ 1 / (p : ℝ) := by positivity
  have hpow : 0 ≤ 1 - 1 / (p : ℝ) := sub_nonneg.mpr ((div_le_iff₀ hp0).mpr (by simpa))
  have hq : 0 ≤ (p : ℝ) - 1 := by linarith
  have hsup : ∀ᵐ x ∂μ, ‖f x‖ₑ ≤ ENNReal.ofReal v := by
    simp only [eLpNorm_exponent_top] at hlTop
    exact (enorm_ae_le_eLpNormEssSup f μ).mono (fun _ hx => hx.trans hlTop)
  have hbound : (∫⁻ x, ‖f x‖ₑ ^ (p : ℝ) ∂μ) ≤
      (ENNReal.ofReal v) ^ ((p : ℝ) - 1) * ENNReal.ofReal u := by
    calc
      _ ≤ ∫⁻ x, (ENNReal.ofReal v) ^ ((p : ℝ) - 1) * ‖f x‖ₑ ∂μ := by
        apply lintegral_mono_ae
        filter_upwards [hsup] with x hx
        conv_lhs => rw [show (p : ℝ) = ((p : ℝ) - 1) + 1 by ring,
          ENNReal.rpow_add_of_nonneg _ _ hq zero_le_one, ENNReal.rpow_one]
        exact mul_le_mul_right' (ENNReal.rpow_le_rpow hx hq) _
      _ = (ENNReal.ofReal v) ^ ((p : ℝ) - 1) * eLpNorm f 1 μ := by
        rw [lintegral_const_mul' _ _ (ENNReal.rpow_lt_top_of_nonneg hq
          ENNReal.ofReal_ne_top).ne, eLpNorm_one_eq_lintegral_enorm]
      _ ≤ _ := mul_le_mul_left' hl1 _
  rw [eLpNorm_nnreal_eq_lintegral hpne]
  calc
    _ ≤ (((ENNReal.ofReal v) ^ ((p : ℝ) - 1)) * ENNReal.ofReal u) ^
        (1 / (p : ℝ)) := ENNReal.rpow_le_rpow hbound hinv
    _ = _ := by
      rw [ENNReal.mul_rpow_of_nonneg _ _ hinv, ← ENNReal.rpow_mul]
      have he : ((p : ℝ) - 1) * (1 / (p : ℝ)) = 1 - 1 / (p : ℝ) := by
        field_simp [hp0.ne']
      rw [he, ENNReal.ofReal_rpow_of_nonneg hv hpow,
        ENNReal.ofReal_rpow_of_nonneg hu hinv, mul_comm, ← ENNReal.ofReal_mul (by positivity)]

/-- Series of actual Lᵖ equivalence classes from the dyadic approximation bounds.
The approximants already have Lᵖ bounds. Their errors need only be a.e. strongly measurable
and satisfy the indicated L¹ and L∞ bounds. The exponent p is chosen so 1 - 1/p < c. -/
theorem summable_dyadic_Lp_pieces {X V : Type*} [MeasurableSpace X]
    [NormedAddCommGroup V] [CompleteSpace V] (μ : Measure X)
    (p : NNReal) (hp : 1 ≤ p) [Fact (1 ≤ (p : ℝ≥0∞))]
    (approx : ℕ → Lp V (p : ℝ≥0∞) μ) (errorTerm : ℕ → X → V) (u v : ℕ → ℝ)
    {A B K c γ : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hγ : 0 < γ)
    (hc : 1 - 1 / (p : ℝ) < c)
    (herror : ∀ n, AEStronglyMeasurable (errorTerm n) μ)
    (hu : ∀ n, 0 ≤ u n) (hv : ∀ n, 0 ≤ v n)
    (hp1 : ∀ n, eLpNorm (errorTerm n) 1 μ ≤ ENNReal.ofReal (u n))
    (hpTop : ∀ n, eLpNorm (errorTerm n) ∞ μ ≤ ENNReal.ofReal (v n))
    (hu' : ∀ n, u n ≤ A * ((2 : ℝ) ^ (-c)) ^ n)
    (hv' : ∀ n, v n ≤ B * ((2 : ℝ) ^ (1 - c)) ^ n)
    (happrox : ∀ n, ‖approx n‖ ≤ K * ((2 : ℝ) ^ (-γ / 2)) ^ n) :
    ∃ h : ∀ n, MemLp (errorTerm n) (p : ℝ≥0∞) μ,
      Summable (fun n => approx n + (h n).toLp (errorTerm n)) := by
  let θ : ℝ := 1 - 1 / (p : ℝ)
  have hpR : (1 : ℝ) ≤ p := by exact_mod_cast hp
  have hθ : 0 ≤ θ := by
    unfold θ
    exact sub_nonneg.mpr ((div_le_iff₀ (by linarith : 0 < (p : ℝ))).mpr (by simpa))
  have hθ' : θ ≤ 1 := by
    unfold θ
    exact sub_le_self _ (one_div_nonneg.mpr (by linarith))
  have heθ : 1 - θ = 1 / (p : ℝ) := by dsimp [θ]; ring
  have hb (n : ℕ) : eLpNorm (errorTerm n) (p : ℝ≥0∞) μ ≤
      ENNReal.ofReal (u n ^ (1 - θ) * v n ^ θ) := by
    rw [heθ]
    exact eLpNorm_le_interpolate_one_top μ (errorTerm n) p hp (hu n) (hv n) (hp1 n) (hpTop n)
  have h (n : ℕ) : MemLp (errorTerm n) (p : ℝ≥0∞) μ :=
    ⟨herror n, (hb n).trans_lt ENNReal.ofReal_lt_top⟩
  refine ⟨h, summable_dyadic_approximations _ approx u v hA hB hθ hθ' hc hγ hu hv
    hu' hv' happrox ?_⟩
  intro n
  rw [add_sub_cancel_left, Lp.norm_toLp]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top (hb n)).trans_eq
    (ENNReal.toReal_ofReal (mul_nonneg (Real.rpow_nonneg (hu n) _) (Real.rpow_nonneg (hv n) _)))

/-- Identify the measure once the limiting integrable function has been shown to agree
against all bounded continuous tests. No sign assumption on the limiting function is
needed: the negative part vanishes because the tested measure is positive. -/
theorem measure_eq_withDensity_of_boundedContinuous_tests {X : Type*}
    [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X] [HasOuterApproxClosed X]
    (ν μ : Measure X) [IsFiniteMeasure ν] {f : X → ℝ} (hm : Measurable f)
    (hf : Integrable f μ)
    (htest : ∀ φ : X →ᵇ ℝ, (∫ x, φ x ∂ν) = ∫ x, φ x * f x ∂μ) :
    ν = μ.withDensity (fun x => ENNReal.ofReal (f x)) := by
  let vp := μ.withDensity (fun x => ENNReal.ofReal (f x))
  let vn := μ.withDensity (fun x => ENNReal.ofReal (-f x))
  haveI hvp : IsFiniteMeasure vp :=
    isFiniteMeasure_withDensity ((lintegral_ofReal_le_lintegral_enorm f).trans_lt hf.2).ne
  haveI hvn : IsFiniteMeasure vn :=
    isFiniteMeasure_withDensity ((lintegral_ofReal_le_lintegral_enorm (fun x => -f x)).trans_lt
      hf.neg.2).ne
  have hs : ν + vn = vp := by
    apply ext_of_forall_integral_eq_of_IsFiniteMeasure
    intro φ
    have hφ : AEStronglyMeasurable (⇑φ) μ := φ.continuous.measurable.aestronglyMeasurable
    have hb : ∃ C : ℝ, ∀ x, ‖φ x‖ ≤ C := ⟨‖φ‖, φ.norm_coe_le_norm⟩
    have hn := (hf.neg.sup (integrable_zero _ _ _)).bdd_mul hφ hb
    change Integrable (fun x => φ x * max (-f x) 0) μ at hn
    rw [integral_add_measure (φ.integrable ν) (φ.integrable vn), htest]
    change _ + (∫ x, φ x ∂μ.withDensity (fun y => ENNReal.ofReal (-f y))) =
      ∫ x, φ x ∂μ.withDensity (fun y => ENNReal.ofReal (f y))
    rw [integral_withDensity_eq_integral_toReal_smul hm.neg.ennreal_ofReal (ae_of_all μ (fun _ => ENNReal.ofReal_lt_top)),
      integral_withDensity_eq_integral_toReal_smul hm.ennreal_ofReal (ae_of_all μ (fun _ => ENNReal.ofReal_lt_top))]
    simp only [smul_eq_mul, ENNReal.toReal_ofReal', mul_comm _ (φ _)]
    rw [← integral_add (hf.bdd_mul hφ hb) hn]
    congr 1
    funext x
    change φ x * f x + φ x * max (-f x) 0 = φ x * max (f x) 0
    rw [← mul_add]
    congr 1
    change f x + max (-f x) 0 = max (f x) 0
    by_cases hx : 0 ≤ f x
    · rw [max_eq_right (neg_nonpos.mpr hx), max_eq_left hx, add_zero]
    · rw [max_eq_left (neg_nonneg.mpr (le_of_not_ge hx)),
        max_eq_right (le_of_not_ge hx), add_neg_cancel]
  have hvn_le : vn ≤ vp := hs ▸ Measure.le_add_left le_rfl
  let N : Set X := {x | f x < 0}
  have hN : MeasurableSet N := measurableSet_lt hm measurable_const
  have hp0 : vp N = 0 := by
    rw [withDensity_apply _ hN]
    trans ∫⁻ _ in N, (0 : ℝ≥0∞) ∂μ
    · apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem (μ := μ) hN] with x hx
      exact ENNReal.ofReal_eq_zero.mpr (le_of_lt hx)
    · simp
  have hn0 : vn Nᶜ = 0 := by
    rw [withDensity_apply _ hN.compl]
    trans ∫⁻ _ in Nᶜ, (0 : ℝ≥0∞) ∂μ
    · apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem (μ := μ) hN.compl] with x hx
      exact ENNReal.ofReal_eq_zero.mpr (neg_nonpos.mpr (le_of_not_gt hx))
    · simp
  have hnN : vn N = 0 := le_antisymm ((hvn_le N).trans_eq hp0) bot_le
  have hnZ : vn = 0 := by
    rw [← Measure.measure_univ_eq_zero, ← Set.union_compl_self N]
    exact le_antisymm ((measure_union_le _ _).trans_eq (by simp [hnN, hn0])) bot_le
  simpa [hnZ] using hs

end Falconer
