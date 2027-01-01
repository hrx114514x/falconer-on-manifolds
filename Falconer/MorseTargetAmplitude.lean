import Falconer.MorseCollarJets
import Falconer.MorseExtendedAmplitude
import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! A bump placed in the fixed Gaussian target gives a common compact
support and a uniform order-sensitive budget for the transported symbols. -/

open Set Metric
open scoped ContDiff Nat
namespace Falconer

variable {P E F G : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [HasContDiffBump E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

theorem exists_morseTarget_amplitude_with_uniform_jets
    {Uₚ : Set P} {U : Set E} {V : Set F} {Kₚ : Set P}
    (hUₚ : IsOpen Uₚ) (hU : IsOpen U) (hV : IsOpen V)
    (hKₚ : IsCompact Kₚ) (hKₚU : Kₚ ⊆ Uₚ)
    (β : ContDiffBump (0 : E)) (hβU : closedBall (0 : E) β.rOut ⊆ U)
    (q : P × E → F) (k : P × E → ℝ)
    (hq : ContDiffOn ℝ ∞ q (Uₚ ×ˢ U)) (hk : ContDiffOn ℝ ∞ k (Uₚ ×ˢ U))
    (hqV : MapsTo q (Uₚ ×ˢ U) V) (N : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ p ∈ Kₚ, ∀ b : F → G, ContDiffOn ℝ ∞ b V →
      ∀ {A B : ℝ}, 1 ≤ A → 0 ≤ B →
        (∀ x ∈ closedBall (0 : E) β.rOut, ∀ i ≤ N,
          ‖iteratedFDerivWithin ℝ i b V (q (p,x))‖ ≤ B * A^i) →
        ∃ a : E → G, ContDiff ℝ ∞ a ∧ tsupport a ⊆ closedBall (0 : E) β.rOut ∧
          EqOn a (fun x => (β x * k (p,x)) • b (q (p,x))) U ∧
          ∀ j ≤ N, ∀ x : E, ‖iteratedFDeriv ℝ j a x‖ ≤ (C * B) * A^j := by
  let K : Set E := closedBall 0 β.rOut
  have hK : IsCompact K := isCompact_closedBall _ _
  have hP : IsOpen (Uₚ ×ˢ U) := hUₚ.prod hU
  have hsub : Kₚ ×ˢ K ⊆ Uₚ ×ˢ U := Set.prod_mono hKₚU hβU
  let m : P × E → ℝ := fun z => β z.2 * k z
  have hm : ContDiffOn ℝ ∞ m (Uₚ ×ˢ U) :=
    (β.contDiff.comp contDiff_snd).contDiffOn.mul hk
  obtain ⟨M,hM,hqD⟩ := exists_morseCollar_fiber_jet_bound hP hq (hKₚ.prod hK) hsub N
  obtain ⟨D,hD,hmD⟩ := exists_morseCollar_fiber_jet_bound hP hm (hKₚ.prod hK) hsub N
  refine ⟨2^N * D * (N ! : ℝ) * M^N, by positivity, ?_⟩
  intro p hp b hb A B hA hB hbD
  let Q : E → F := fun x => q (p,x)
  let w : E → ℝ := fun x => m (p,x)
  have hmap : MapsTo (fun x : E => (p,x)) U (Uₚ ×ˢ U) := fun x hx => ⟨hKₚU hp,hx⟩
  have hslice : ContDiff ℝ ∞ (fun x : E => (p,x)) := contDiff_const.prodMk contDiff_id
  have hQ : ContDiffOn ℝ ∞ Q U := hq.comp hslice.contDiffOn hmap
  have hw : ContDiffOn ℝ ∞ w U := hm.comp hslice.contDiffOn hmap
  have hzero : ∀ x ∈ U \ K, w x • b (Q x) = 0 := by
    intro x hx
    have hn : β.rOut ≤ dist x 0 := le_of_lt (lt_of_not_ge hx.2)
    change (β x * k (p,x)) • b (q (p,x)) = 0
    rw [β.zero_of_le_dist hn, zero_mul, zero_smul]
  have hq' : ∀ x ∈ K, ∀ i, 1 ≤ i → i ≤ N →
      ‖iteratedFDerivWithin ℝ i Q U x‖ ≤ M ^ i := by
    intro x hx i hi hiN
    have hle := hqD i hiN (p,x) ⟨hp,hx⟩
    have hix : (i : WithTop ℕ∞) ≤ ∞ := WithTop.coe_le_coe.mpr le_top
    rw [iteratedFDerivWithin_eq_iteratedFDeriv hU.uniqueDiffOn
      ((hQ.of_le hix).contDiffAt (hU.mem_nhds (hβU hx))) (hβU hx)]
    exact hle.trans (by
      simpa using (pow_le_pow_right₀ hM hi : M^1 ≤ M^i))
  have hm' : ∀ x ∈ K, ∀ i ≤ N, ‖iteratedFDerivWithin ℝ i w U x‖ ≤ D := by
    intro x hx i hi
    have hix : (i : WithTop ℕ∞) ≤ ∞ := WithTop.coe_le_coe.mpr le_top
    rw [iteratedFDerivWithin_eq_iteratedFDeriv hU.uniqueDiffOn
      ((hw.of_le hix).contDiffAt (hU.mem_nhds (hβU hx))) (hβU hx)]
    exact hmD i hi (p,x) ⟨hp,hx⟩
  obtain ⟨a, ha, hsup, he, hj⟩ := exists_morse_compact_amplitude_with_jets
    hU hV hK hβU (hqV.comp hmap) hQ hb hw hzero N hA hB hM
    (zero_le_one.trans hD) hbD hq' hm'
  refine ⟨a,ha,hsup,he,fun j hj' x => (hj j hj' x).trans_eq ?_⟩
  ring

end Falconer
