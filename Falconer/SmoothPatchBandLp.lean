import Falconer.SmoothPatchBandBernstein
import Falconer.Dyadic
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

open MeasureTheory Set Filter
open scoped FourierTransform ENNReal NNReal Topology BigOperators
namespace Falconer
noncomputable section

/-- Pointwise Bernstein size from reproduction: the actual band L¹ norm,
not the original measure mass, pays the supremum. -/
theorem patchBand_reproduced_sup (μ : Measure ℝ) [IsFiniteMeasure μ]
    (K H : SchwartzMap ℝ ℂ)
    (hp : ∀ r, (𝓕 H) r * (𝓕 K) r = (𝓕 K) r)
    (B : ℝ) (hB : ∀ x, ‖H x‖ ≤ B) (x : ℝ) :
    ‖patchBandDensity μ K x‖ ≤ B * ∫ y, ‖patchBandDensity μ K y‖ := by
  let u := patchBandDensity μ K
  have hu : Integrable u := patchBand_density_integrable μ K
  have hi : Integrable (fun y => H (x-y) * u y) := by
    apply (hu.norm.const_mul B).mono'
      ((H.continuous.comp (continuous_const.sub continuous_id)).aestronglyMeasurable.mul hu.aestronglyMeasurable)
    exact Filter.Eventually.of_forall (fun y => by
      change ‖H (x-y)*u y‖ ≤ B*‖u y‖
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (hB _) (norm_nonneg _))
  rw [← patchBand_reproduce μ K H hp x]
  calc
    _ ≤ ∫ y, ‖H (x-y)*u y‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ y, B * ‖u y‖ := integral_mono hi.norm (hu.norm.const_mul B) (fun y => by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (hB _) (norm_nonneg _))
    _ = _ := by rw [integral_const_mul]

/-- Uniform pointwise Bernstein bound for any true physical band
with frequency upper support C R. -/
theorem patchBand_sup_uniform (C : ℝ) (hC : 0 < C) :
    ∃ D ≥ (0 : ℝ), ∀ (R : ℝ), 0 < R →
      ∀ (μ : Measure ℝ) [IsFiniteMeasure μ] (K : SchwartzMap ℝ ℂ),
      (∀ r, C*R < |r| → (𝓕 K) r = 0) → ∀ x : ℝ,
      ‖patchBandDensity μ K x‖ ≤ (D*R) * ∫ y, ‖patchBandDensity μ K y‖ := by
  obtain ⟨H,_,hplateau,_⟩ := smoothPatch_exists_compact_multiplier (E := ℝ) C hC
  let D := SchwartzMap.seminorm ℝ 0 0 H
  refine ⟨D,apply_nonneg _ _,?_⟩
  intro R hR μ _ K hK x
  obtain ⟨HR,hHR,hF⟩ := smoothPatch_exists_scaled_kernel H R hR
  have hHR' (z : ℝ) : HR z = (R:ℂ)*H (R*z) := by
    simpa [Module.finrank_self,pow_one,smul_eq_mul] using hHR z
  have hp (r : ℝ) : (𝓕 HR) r * (𝓕 K) r = (𝓕 K) r := by
    by_cases hr : C*R < |r|
    · rw [hK r hr,mul_zero]
    · have hle : ‖-(R⁻¹ • r)‖ ≤ C := by
        rw [norm_neg,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hR),mul_comm,← div_eq_mul_inv]
        exact (div_le_iff₀ hR).mpr (le_of_not_gt hr)
      have he := hplateau _ hle
      rw [neg_neg] at he
      rw [hF,he,one_mul]
  apply patchBand_reproduced_sup μ K HR hp
  intro z
  rw [hHR',norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hR,mul_comm D R]
  exact mul_le_mul_of_nonneg_left (by
    simpa [D] using SchwartzMap.norm_pow_mul_le_seminorm ℝ H 0 (R*z)) hR.le

/-- A geometrically summable family of physical L¹ bands with dyadic
frequency bounds is summable in every finite Lᵖ with 1-1/p<c. -/
theorem patchBand_dyadic_summable_Lp
    (μ : Measure ℝ) [IsFiniteMeasure μ]
    (K : ℕ → SchwartzMap ℝ ℂ)
    (C A c : ℝ) (hC : 0 < C) (hA : 0 ≤ A)
    (hs : ∀ n r, C*(2:ℝ)^n < |r| → (𝓕 (K n)) r = 0)
    (hL1 : ∀ n, (∫ x, ‖patchBandDensity μ (K n) x‖) ≤ A*((2:ℝ)^(-c))^n)
    (p : NNReal) (hp : 1 ≤ p) [Fact (1 ≤ (p : ℝ≥0∞))]
    (hc : 1 - 1 / (p : ℝ) < c) :
    ∃ hm : ∀ n, MemLp (patchBandDensity μ (K n)) (p : ℝ≥0∞) volume,
      Summable (fun n => (hm n).toLp (patchBandDensity μ (K n))) := by
  obtain ⟨D,hD,hpoint⟩ := patchBand_sup_uniform C hC
  let u (n : ℕ) := A*((2:ℝ)^(-c))^n
  let v (n : ℕ) := D*A*((2:ℝ)^(1-c))^n
  have hu (n : ℕ) : 0 ≤ u n := by dsimp [u]; positivity
  have hv (n : ℕ) : 0 ≤ v n := by dsimp [v]; positivity
  have hInt (n : ℕ) := patchBand_density_integrable μ (K n)
  have hp1 (n : ℕ) : eLpNorm (patchBandDensity μ (K n)) 1 volume ≤ ENNReal.ofReal (u n) := by
    rw [eLpNorm_one_eq_lintegral_enorm,← ofReal_integral_norm_eq_lintegral_enorm (hInt n)]
    exact ENNReal.ofReal_le_ofReal (hL1 n)
  have hpTop (n : ℕ) : eLpNorm (patchBandDensity μ (K n)) ∞ volume ≤ ENNReal.ofReal (v n) := by
    rw [eLpNorm_exponent_top]
    apply eLpNormEssSup_le_of_ae_enorm_bound
    exact Filter.Eventually.of_forall (fun x => by
      rw [← ofReal_norm_eq_enorm]
      apply ENNReal.ofReal_le_ofReal
      calc
        _ ≤ (D*(2:ℝ)^n) * ∫ y, ‖patchBandDensity μ (K n) y‖ :=
          hpoint ((2:ℝ)^n) (by positivity) μ (K n) (hs n) x
        _ ≤ (D*(2:ℝ)^n) * u n := mul_le_mul_of_nonneg_left (hL1 n) (by positivity)
        _ = v n := by
          dsimp [u,v]
          rw [show (1-c:ℝ) = 1 + -c by ring,Real.rpow_add (by norm_num : (0:ℝ)<2),
            Real.rpow_one,mul_pow]
          ring)
  obtain ⟨hm,hsum⟩ := summable_dyadic_Lp_pieces volume p hp
    (fun _ => (0 : Lp ℂ (p : ℝ≥0∞) volume)) (fun n => patchBandDensity μ (K n)) u v
    (K := 0) (γ := 1) hA (mul_nonneg hD hA) (by norm_num) hc
    (fun n => (hInt n).aestronglyMeasurable) hu hv hp1 hpTop (fun _ => le_rfl)
    (fun _ => le_rfl) (fun n => by simp)
  refine ⟨hm,?_⟩
  simpa only [zero_add] using hsum

/-- A positive decay exponent always permits a finite p strictly above one. -/
theorem patchBand_exists_p (c : ℝ) (hc : 0 < c) :
    ∃ p : NNReal, 1 < p ∧ 1 - 1/(p:ℝ) < c := by
  let d := min c 1 / 2
  have hd : 0 < d := div_pos (lt_min hc zero_lt_one) (by norm_num)
  have hdc : d < c := by dsimp [d]; linarith [min_le_left c 1]
  let p : NNReal := ⟨1+d,by positivity⟩
  refine ⟨p,?_,?_⟩
  · exact_mod_cast (show 1 < 1+d by linarith)
  · change 1 - 1/(1+d) < c
    have h : 1 - 1/(1+d) ≤ d := by
      have hpos : 0 < 1+d := by positivity
      have he : 1 - 1/(1+d) = d/(1+d) := by field_simp
      rw [he]
      exact (div_le_iff₀ hpos).2 (by nlinarith [sq_nonneg d])
    exact h.trans_lt hdc

/-- Partial sums in different Lp spaces represent the same functions a.e. -/
theorem patchBand_coe_partial_sum {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (f : ℕ → ℝ → ℂ) (hm : ∀ n, MemLp (f n) p volume) (n : ℕ) :
    ((∑ j ∈ Finset.range n, (hm j).toLp (f j) : Lp ℂ p volume) : ℝ → ℂ) =ᵐ[volume]
      fun x => ∑ j ∈ Finset.range n, f j x := by
  induction n with
  | zero =>
    simpa using (Lp.coeFn_zero ℂ p (volume : Measure ℝ))
  | succ n ih =>
    rw [Finset.sum_range_succ]
    filter_upwards [Lp.coeFn_add (∑ j ∈ Finset.range n, (hm j).toLp (f j)) ((hm n).toLp (f n)),
      (hm n).coeFn_toLp,ih] with x hx hx' hsum
    rw [Finset.sum_range_succ]
    change _ = _
    simpa only [Pi.add_apply,hx',hsum] using hx

/-- The L¹ and finite Lᵖ sums are a.e. equal by uniqueness of the limit
in measure. This identifies the actual previously constructed L¹ density
without a second representation or a compact-support restriction. -/
theorem patchBand_Lp_same_limit {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (f : ℕ → ℝ → ℂ) (h1 : ∀ n, MemLp (f n) 1 volume)
    (hp : ∀ n, MemLp (f n) p volume)
    (hs1 : Summable (fun n => (h1 n).toLp (f n)))
    (hsp : Summable (fun n => (hp n).toLp (f n))) :
    ((∑' n, (h1 n).toLp (f n) : Lp ℂ 1 volume) : ℝ → ℂ) =ᵐ[volume]
      ((∑' n, (hp n).toLp (f n) : Lp ℂ p volume) : ℝ → ℂ) := by
  have ht1 := tendstoInMeasure_of_tendsto_Lp hs1.hasSum.tendsto_sum_nat
  have htp := tendstoInMeasure_of_tendsto_Lp hsp.hasSum.tendsto_sum_nat
  apply tendstoInMeasure_ae_unique
    (ht1.congr_left (patchBand_coe_partial_sum f h1))
    (htp.congr_left (patchBand_coe_partial_sum f hp))

/-- The same geometric L¹ sum of actual bands belongs to a finite Lᵖ
with p strictly greater than one. -/
theorem patchBand_L1_sum_memLp_gt_one
    (μ : Measure ℝ) [IsFiniteMeasure μ]
    (K : ℕ → SchwartzMap ℝ ℂ)
    (C A c : ℝ) (hC : 0 < C) (hA : 0 ≤ A) (hc : 0 < c)
    (hs : ∀ n r, C*(2:ℝ)^n < |r| → (𝓕 (K n)) r = 0)
    (hL1 : ∀ n, (∫ x, ‖patchBandDensity μ (K n) x‖) ≤ A*((2:ℝ)^(-c))^n)
    (h1 : ∀ n, MemLp (patchBandDensity μ (K n)) 1 volume)
    (hs1 : Summable (fun n => (h1 n).toLp (patchBandDensity μ (K n)))) :
    ∃ p : NNReal, 1 < p ∧ MemLp
      ((∑' n, (h1 n).toLp (patchBandDensity μ (K n)) : Lp ℂ 1 volume) : ℝ → ℂ)
      (p : ℝ≥0∞) volume := by
  obtain ⟨p,hp,hpc⟩ := patchBand_exists_p c hc
  haveI : Fact (1 ≤ (p : ℝ≥0∞)) := ⟨by exact_mod_cast hp.le⟩
  obtain ⟨hm,hsum⟩ := patchBand_dyadic_summable_Lp μ K C A c hC hA hs hL1 p hp.le hpc
  have he := patchBand_Lp_same_limit (fun n => patchBandDensity μ (K n)) h1 hm hs1 hsum
  refine ⟨p,hp,?_⟩
  exact (Lp.memLp _).ae_eq he.symm

end
end Falconer
