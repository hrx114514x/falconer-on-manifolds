import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Complex.Basic

open scoped ContDiff BigOperators ComplexConjugate
namespace Falconer

noncomputable def angularJetMul (A B : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ i ∈ Finset.range (n+1), (n.choose i : ℝ) * A i * B (n-i)

theorem angularJetMul_nonneg {A B : ℕ → ℝ} (hA : ∀ i, 0 ≤ A i) (hB : ∀ i, 0 ≤ B i) :
    ∀ n, 0 ≤ angularJetMul A B n := by
  intro n
  unfold angularJetMul
  exact Finset.sum_nonneg fun i _ =>
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hA i)) (hB _)

theorem norm_iteratedDeriv_angular_mul_le {f g : ℝ → ℂ} {A B : ℕ → ℝ}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (hA : ∀ i, 0 ≤ A i) {W : ℝ} (hW : 0 ≤ W) (x : ℝ) (n : ℕ)
    (ha : ∀ i ≤ n, ‖iteratedDeriv i f x‖ ≤ A i * W^i)
    (hb : ∀ i ≤ n, ‖iteratedDeriv i g x‖ ≤ B i * W^i) :
    ‖iteratedDeriv n (fun y => f y * g y) x‖ ≤ angularJetMul A B n * W^n := by
  have hp := norm_iteratedFDeriv_mul_le hf hg x (n := n) (WithTop.coe_le_coe.mpr le_top)
  simp only [norm_iteratedFDeriv_eq_norm_iteratedDeriv] at hp
  refine hp.trans ?_
  rw [angularJetMul, Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i hi
  have hi' : i ≤ n := by have := Finset.mem_range.mp hi; omega
  calc
    _ ≤ (n.choose i : ℝ) * (A i * W^i) * (B (n-i) * W^(n-i)) := by
      apply mul_le_mul
      · exact mul_le_mul_of_nonneg_left (ha i hi') (Nat.cast_nonneg _)
      · exact hb _ (Nat.sub_le _ _)
      · exact norm_nonneg _
      · exact mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (hA i) (pow_nonneg hW _))
    _ = _ := by
      have he : W^i * W^(n-i) = W^n := by
        rw [← pow_add, Nat.add_sub_of_le hi']
      rw [← he]
      ring

theorem norm_iteratedDeriv_conj_eq {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f)
    (x : ℝ) (n : ℕ) :
    ‖iteratedDeriv n (fun y => conj (f y)) x‖ = ‖iteratedDeriv n f x‖ := by
  rw [← norm_iteratedFDeriv_eq_norm_iteratedDeriv, ← norm_iteratedFDeriv_eq_norm_iteratedDeriv]
  exact Complex.conjLIE.toLinearIsometry.norm_iteratedFDeriv_comp_left
    hf.contDiffAt (WithTop.coe_le_coe.mpr le_top)

theorem norm_iteratedDeriv_selected_cap_amplitude_le
    {w b c d : ℝ → ℂ} {A B C D : ℕ → ℝ}
    (hw : ContDiff ℝ ∞ w) (hb : ContDiff ℝ ∞ b)
    (hc : ContDiff ℝ ∞ c) (hd : ContDiff ℝ ∞ d)
    (hA : ∀ i, 0 ≤ A i) (hB : ∀ i, 0 ≤ B i) (hC : ∀ i, 0 ≤ C i)
    {W : ℝ} (hW : 0 ≤ W) (x : ℝ) (n : ℕ)
    (jA : ∀ i ≤ n, ‖iteratedDeriv i w x‖ ≤ A i * W^i)
    (jB : ∀ i ≤ n, ‖iteratedDeriv i b x‖ ≤ B i * W^i)
    (jC : ∀ i ≤ n, ‖iteratedDeriv i c x‖ ≤ C i * W^i)
    (jD : ∀ i ≤ n, ‖iteratedDeriv i d x‖ ≤ D i * W^i) :
    ‖iteratedDeriv n (fun y => w y * b y * conj (c y) * d y) x‖ ≤
      angularJetMul (angularJetMul (angularJetMul A B) C) D n * W^n := by
  have hc' : ContDiff ℝ ∞ (fun y => conj (c y)) :=
    (Complex.conjCLE : ℂ →L[ℝ] ℂ).contDiff.comp hc
  refine norm_iteratedDeriv_angular_mul_le ((hw.mul hb).mul hc') hd
    (angularJetMul_nonneg (angularJetMul_nonneg hA hB) hC) hW x n ?_ jD
  intro i hi
  refine norm_iteratedDeriv_angular_mul_le (hw.mul hb) hc'
    (angularJetMul_nonneg hA hB) hW x i ?_ ?_
  · intro j hj
    exact norm_iteratedDeriv_angular_mul_le hw hb hA hW x j
      (fun k hk => jA k (hk.trans (hj.trans hi)))
      (fun k hk => jB k (hk.trans (hj.trans hi)))
  · intro j hj
    rw [norm_iteratedDeriv_conj_eq hc]
    exact jC j (hj.trans hi)

end Falconer
