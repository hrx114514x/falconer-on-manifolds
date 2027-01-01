import Falconer.ParametricFourier
import Falconer.MorseFourierBudget
import Falconer.MorseCollarJets

/-! A jointly smooth coefficient with fixed compact spatial support has
frequency-independent bounds for every fixed angular differential word
on compact parameter sets. No spatial derivatives of endpoint masks enter. -/
open Set MeasureTheory
open scoped ContDiff FourierTransform SchwartzMap

namespace Falconer

variable {P V : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [ProperSpace P]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

theorem contDiff_joint_angular_word {f : P → V → ℂ}
    (hf : ContDiff ℝ ∞ (Function.uncurry f)) (n : ℕ) (m : Fin n → P) :
    ContDiff ℝ ∞ (fun p : P × V => iteratedFDeriv ℝ n (fun q => f q p.2) p.1 m) := by
  let L := ContinuousLinearMap.inl ℝ P V
  let E := ContinuousMultilinearMap.apply (𝕜 := ℝ) (F := ℂ) (fun _ : Fin n => P × V) (fun i => L (m i))
  have hD : ContDiff ℝ ∞ (iteratedFDeriv ℝ n (Function.uncurry f)) :=
    hf.iteratedFDeriv_right (i := n) (le_of_eq (by norm_cast))
  have hEq : (fun p : P × V => iteratedFDeriv ℝ n (fun q => f q p.2) p.1 m) =
      E ∘ iteratedFDeriv ℝ n (Function.uncurry f) := by
    funext px
    rcases px with ⟨p,x⟩
    let G (z : P × V) := Function.uncurry f ((0,x) + z)
    have hG : ContDiff ℝ n G := (hf.of_le (WithTop.coe_le_coe.mpr le_top)).comp
      (contDiff_const.add contDiff_id)
    have he : (fun q => f q x) = G ∘ L := by funext q; simp [G, L, Function.comp_def]
    rw [he, L.iteratedFDeriv_comp_right hG p le_rfl]
    change (iteratedFDeriv ℝ n ((Function.uncurry f) ∘ (fun z : P × V => (0,x) + z)) (L p))
      (fun i => L (m i)) = _
    dsimp only [Function.comp_def]
    rw [iteratedFDeriv_comp_add_left]
    simp [E,L]
  rw [hEq]
  exact E.contDiff.comp hD

theorem angular_word_uniform_separation {f : P → V → ℂ} {K A : Set _}
    (hK : IsCompact (K : Set V)) (hA : IsCompact (A : Set P))
    (hf : ContDiff ℝ ∞ (Function.uncurry f))
    (hs : ∀ p x, x ∉ K → f p x = 0) (n : ℕ) (m : Fin n → P) :
    ∃ B ≥ (0 : ℝ), ∀ p ∈ A, ∀ ξ : V,
      ‖iteratedFDeriv ℝ n (fun q => separatedCoefficient (f q) ξ) p m‖ ≤ B := by
  let g (p : P) (x : V) := iteratedFDeriv ℝ n (fun q => f q x) p m
  have hg : ContDiff ℝ ∞ (Function.uncurry g) := contDiff_joint_angular_word hf n m
  have hzero (p : P) (x : V) (hx : x ∉ K) : g p x = 0 := by
    have he : (fun q => f q x) = fun _ => 0 := funext fun q => hs q x hx
    dsimp [g]
    rw [he]
    cases n with
    | zero => exact iteratedFDeriv_zero_apply m
    | succ n => rw [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero n)]; rfl
  have hS (p : P) : tsupport (g p) ⊆ K :=
    closure_minimal (fun x hx => by by_contra hn; exact hx (hzero p x hn)) hK.isClosed
  let l := Module.finrank ℝ V + 1
  obtain ⟨M, hM, hJ⟩ := exists_morseCollar_fiber_jet_bound (U := univ)
    isOpen_univ hg.contDiffOn (hA.prod hK) (subset_univ _) l
  have hi (p : P) (hp : p ∈ A) (j : ℕ) (hj : j ≤ l) :
      (∫ x : V, ‖iteratedFDeriv ℝ j (g p) x‖) ≤ M * volume.real K :=
    integral_norm_deriv_le_compact_budget j hK (hS p)
      (fun x hx => hJ j hj (p,x) ⟨hp,hx⟩)
  have hi0 (p : P) (hp : p ∈ A) : (∫ x : V, ‖g p x‖) ≤ M * volume.real K := by
    simpa only [norm_iteratedFDeriv_zero] using hi p hp 0 (Nat.zero_le _)
  let B : ℝ := 2 ^ l * (M * volume.real K + 2 ^ l * ∑ _j ∈ Finset.range (l + 1), M * volume.real K)
  refine ⟨B, by dsimp [B]; positivity, ?_⟩
  intro p hp ξ
  have hEq := iteratedFDeriv_separatedCoefficient_apply (f := f) hK n (hf.of_le (WithTop.coe_le_coe.mpr le_top)) hs ξ p m
  rw [hEq]
  have hgp : ContDiff ℝ ∞ (g p) := hg.comp (contDiff_const.prodMk contDiff_id)
  have hgc : HasCompactSupport (g p) := hK.of_isClosed_subset isClosed_closure (hS p)
  refine (norm_separatedCoefficient_compact_le (g p) hgp hgc ξ).trans ?_
  dsimp only
  change 2 ^ l * ((∫ x : V, ‖g p x‖) + 2 ^ l *
    ∑ j ∈ Finset.range (l + 1), ∫ x : V, ‖iteratedFDeriv ℝ j (g p) x‖) ≤ B
  exact mul_le_mul_of_nonneg_left (add_le_add (hi0 p hp)
    (mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun j hj =>
      hi p hp j (Nat.le_of_lt_succ (Finset.mem_range.mp hj)))) (by positivity))) (by positivity)

end Falconer
