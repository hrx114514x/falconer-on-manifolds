import Falconer.MorseChartJets
import Falconer.SmoothMorseExtension

/-! The local transformed symbol produces a global compact amplitude with
uniform angular-scale jets suitable for the Gaussian expansion. -/

open Set
open scoped ContDiff Nat

namespace Falconer

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

theorem exists_morse_compact_amplitude_with_jets
    {U K : Set E} {V : Set F} {q : E → F} {b : F → G} {k : E → ℝ}
    (hU : IsOpen U) (hV : IsOpen V) (hK : IsCompact K) (hKU : K ⊆ U)
    (hqV : MapsTo q U V) (hq : ContDiffOn ℝ ∞ q U) (hb : ContDiffOn ℝ ∞ b V)
    (hk : ContDiffOn ℝ ∞ k U)
    (hzero : ∀ x ∈ U \ K, k x • b (q x) = 0)
    (N : ℕ) {A B M C : ℝ} (hA : 1 ≤ A) (hB : 0 ≤ B) (hM : 1 ≤ M) (hC : 0 ≤ C)
    (hbD : ∀ x ∈ K, ∀ i ≤ N, ‖iteratedFDerivWithin ℝ i b V (q x)‖ ≤ B * A ^ i)
    (hqD : ∀ x ∈ K, ∀ i, 1 ≤ i → i ≤ N → ‖iteratedFDerivWithin ℝ i q U x‖ ≤ M ^ i)
    (hkD : ∀ x ∈ K, ∀ i ≤ N, ‖iteratedFDerivWithin ℝ i k U x‖ ≤ C) :
    ∃ a : E → G, ContDiff ℝ ∞ a ∧ tsupport a ⊆ K ∧
      EqOn a (fun x => k x • b (q x)) U ∧
      ∀ j ≤ N, ∀ x : E,
        ‖iteratedFDeriv ℝ j a x‖ ≤ (2 ^ N * C * (N ! : ℝ) * B * M ^ N) * A ^ j := by
  obtain ⟨a, ha, _, haU, ha0⟩ := smooth_zero_extension_inside_compact hU hK hKU
    (fun x => k x • b (q x)) (hk.smul (hb.comp hq hqV)) hzero
  have hz (x : E) (hx : x ∉ K) : a x = 0 := by
    by_cases hu : x ∈ U
    · exact (haU x hu).trans (hzero x ⟨hu, hx⟩)
    · exact ha0 x hu
  have hsupport : tsupport a ⊆ K :=
    closure_minimal (fun x hx => Classical.byContradiction fun h => hx (hz x h)) hK.isClosed
  refine ⟨a, ha, hsupport, haU, fun j hj x => ?_⟩
  have hj' : (j : WithTop ℕ∞) ≤ ∞ := WithTop.coe_le_coe.mpr le_top
  apply norm_iteratedFDeriv_morseExtension_le hU.uniqueDiffOn hKU hK.isClosed (ha.of_le hj')
    haU hz (by positivity) _ x
  intro y hy
  refine (norm_iteratedFDerivWithin_morseAmplitude_le hU.uniqueDiffOn hV.uniqueDiffOn
    (hKU hy) hqV (hq.of_le hj') (hb.of_le hj') (hk.of_le hj') hA hB hM hC
    (fun i hi => hbD y hy i (hi.trans hj))
    (fun i hi hi' => hqD y hy i hi (hi'.trans hj))
    (fun i hi => hkD y hy i (hi.trans hj))).trans ?_
  have hf : (j ! : ℝ) ≤ N ! := by exact_mod_cast Nat.factorial_le hj
  have htwo : (2 : ℝ) ^ j ≤ 2 ^ N := pow_le_pow_right₀ (by norm_num) hj
  have hm : M ^ j ≤ M ^ N := pow_le_pow_right₀ hM hj
  calc
    _ ≤ 2 ^ N * C * ((N ! : ℝ) * (B * A ^ j) * M ^ N) :=
      mul_le_mul (mul_le_mul_of_nonneg_right htwo hC)
        (mul_le_mul (mul_le_mul_of_nonneg_right hf (by positivity)) hm
          (by positivity) (by positivity)) (by positivity) (by positivity)
    _ = _ := by ring

end Falconer
