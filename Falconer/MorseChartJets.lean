import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic

/-! Order-sensitive symbol budgets in inverse Morse coordinates. -/
open Set
open scoped ContDiff Nat BigOperators

namespace Falconer

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

theorem norm_iteratedFDerivWithin_morseComposition_le
    {U : Set E} {V : Set F} {q : E → F} {b : F → G} {x : E} {j : ℕ}
    (hU : UniqueDiffOn ℝ U) (hV : UniqueDiffOn ℝ V)
    (hx : x ∈ U) (hqV : MapsTo q U V)
    (hq : ContDiffOn ℝ j q U) (hb : ContDiffOn ℝ j b V)
    {A B M : ℝ} (hA : 1 ≤ A) (hB : 0 ≤ B)
    (hbD : ∀ i ≤ j, ‖iteratedFDerivWithin ℝ i b V (q x)‖ ≤ B * A ^ i)
    (hqD : ∀ i, 1 ≤ i → i ≤ j → ‖iteratedFDerivWithin ℝ i q U x‖ ≤ M ^ i) :
    ‖iteratedFDerivWithin ℝ j (b ∘ q) U x‖ ≤ j ! * (B * A ^ j) * M ^ j := by
  apply norm_iteratedFDerivWithin_comp_le hb hq le_rfl hV hU hqV hx _ hqD
  intro i hi
  exact (hbD i hi).trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hA hi) hB)

theorem norm_iteratedFDerivWithin_morseAmplitude_le
    {U : Set E} {V : Set F} {q : E → F} {b : F → G} {k : E → ℝ}
    {x : E} {j : ℕ}
    (hU : UniqueDiffOn ℝ U) (hV : UniqueDiffOn ℝ V)
    (hx : x ∈ U) (hqV : MapsTo q U V)
    (hq : ContDiffOn ℝ j q U) (hb : ContDiffOn ℝ j b V)
    (hk : ContDiffOn ℝ j k U)
    {A B M C : ℝ} (hA : 1 ≤ A) (hB : 0 ≤ B) (hM : 1 ≤ M) (hC : 0 ≤ C)
    (hbD : ∀ i ≤ j, ‖iteratedFDerivWithin ℝ i b V (q x)‖ ≤ B * A ^ i)
    (hqD : ∀ i, 1 ≤ i → i ≤ j → ‖iteratedFDerivWithin ℝ i q U x‖ ≤ M ^ i)
    (hkD : ∀ i ≤ j, ‖iteratedFDerivWithin ℝ i k U x‖ ≤ C) :
    ‖iteratedFDerivWithin ℝ j (fun y => k y • b (q y)) U x‖ ≤
      2 ^ j * C * (j ! * (B * A ^ j) * M ^ j) := by
  have hcmp (l : ℕ) (hl : l ≤ j) :
      ‖iteratedFDerivWithin ℝ l (b ∘ q) U x‖ ≤ j ! * (B * A ^ j) * M ^ j := by
    have hl' : (↑l : WithTop ℕ∞) ≤ j := by exact_mod_cast hl
    refine (norm_iteratedFDerivWithin_morseComposition_le hU hV hx hqV
      (hq.of_le hl') (hb.of_le hl') hA hB
      (fun i hi => hbD i (hi.trans hl)) (fun i h1 hi => hqD i h1 (hi.trans hl))).trans ?_
    have hf : (l ! : ℝ) ≤ j ! := by exact_mod_cast Nat.factorial_le hl
    have ha := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hA hl) hB
    have hm := pow_le_pow_right₀ hM hl
    exact mul_le_mul (mul_le_mul hf ha (by positivity) (by positivity))
      hm (by positivity) (by positivity)
  refine (norm_iteratedFDerivWithin_smul_le hk (hb.comp hq hqV) hU hx le_rfl).trans ?_
  calc
    _ ≤ ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * C *
        (j ! * (B * A ^ j) * M ^ j) := by
      apply Finset.sum_le_sum
      intro i hi
      have hle := Finset.mem_range_succ_iff.mp hi
      exact mul_le_mul
        (mul_le_mul_of_nonneg_left (hkD i hle) (by positivity))
        (hcmp _ (Nat.sub_le _ _)) (norm_nonneg _) (by positivity)
    _ = _ := by
      rw [← Finset.sum_mul, ← Finset.sum_mul]
      have hc : ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) = 2 ^ j := by
        exact_mod_cast Nat.sum_range_choose j
      rw [hc]


/-- A smooth zero extension preserves all the local jet estimates on the
closed support, and its jets vanish away from that set. -/
theorem norm_iteratedFDeriv_morseExtension_le
    {U K : Set E} {a a₀ : E → G} {j : ℕ} {bound : ℝ}
    (hU : UniqueDiffOn ℝ U) (hKU : K ⊆ U)
    (hK : IsClosed K) (ha : ContDiff ℝ j a)
    (haU : EqOn a a₀ U) (haK : ∀ x ∉ K, a x = 0) (hb0 : 0 ≤ bound)
    (hb : ∀ x ∈ K, ‖iteratedFDerivWithin ℝ j a₀ U x‖ ≤ bound) (x : E) :
    ‖iteratedFDeriv ℝ j a x‖ ≤ bound := by
  by_cases hx : x ∈ K
  · have hxU := hKU hx
    rw [← iteratedFDerivWithin_eq_iteratedFDeriv hU ha.contDiffAt hxU,
      iteratedFDerivWithin_congr haU hxU]
    exact hb x hx
  · have hs : tsupport a ⊆ K := closure_minimal
      (fun y hy => Classical.byContradiction fun h => hy (haK y h)) hK
    have hz : iteratedFDeriv ℝ j a x = 0 := image_eq_zero_of_nmem_tsupport
      (fun h => hx (hs (tsupport_iteratedFDeriv_subset j h)))
    simpa [hz] using hb0

end Falconer
