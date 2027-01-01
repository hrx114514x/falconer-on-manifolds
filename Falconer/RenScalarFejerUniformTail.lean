import Falconer.RenScalarFiniteFejerTail
namespace Falconer
noncomputable section
open Finset Set
open scoped BigOperators ComplexConjugate
open Classical
set_option maxHeartbeats 2000000

/-- Cutoff uniform even over the ambient finite index type. -/
theorem renFiniteFejer_uniform_decay_cutoff {C p J₀ : ℝ} (hC : 0 ≤ C) (hp : 1 < p) (hJ₀ : 0 ≤ J₀) :
    ∃ J : ℝ, J₀ ≤ J ∧ 1 ≤ J ∧
      ∀ {ι : Type} [Fintype ι] (w x : ι→ℝ) (N : ℕ),
      (∀ n : ℤ, J₀ < |(n:ℝ)| → |(n:ℝ)| ≤ (N:ℝ) →
        ‖renFiniteChar w x n‖^2 ≤ C*|(n:ℝ)|^(-p)) →
      ∀ j∈range N, ∑ l∈(range N).filter (fun l : ℕ => J < |(j:ℝ)-(l:ℝ)|),
        ‖renFiniteChar w x ((j:ℝ)-(l:ℝ))‖^2 ≤ 1/2 := by
  let F := fun n : ℤ => C*|(n:ℝ)|^(-p)
  have hF : Summable F := (Real.summable_abs_int_rpow hp).mul_left C
  obtain ⟨S,hS⟩ := summable_iff_vanishing_norm.mp hF (1/2) (by norm_num)
  let J := J₀+1+∑ n∈S,|(n:ℝ)|
  have hsum : 0 ≤ ∑ n∈S,|(n:ℝ)| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hJ : J₀ ≤ J := by dsimp [J]; linarith
  refine ⟨J,hJ,by dsimp [J]; linarith,?_⟩
  intro ι _ w x N hdec j hj
  let B := (range N).filter (fun l : ℕ => J < |(j:ℝ)-(l:ℝ)|)
  let f := fun l : ℕ => (j:ℤ)-(l:ℤ)
  let T := B.image f
  have hf : Function.Injective f := by intro a b hab; dsimp [f] at hab; omega
  have hfR (l : ℕ) : (f l:ℝ)=(j:ℝ)-(l:ℝ) := by dsimp [f]; push_cast; rfl
  have hdis : Disjoint T S := by
    apply Finset.disjoint_left.mpr
    intro n hn hNS
    obtain ⟨l,hl,rfl⟩ := Finset.mem_image.mp hn
    have hlarge := (Finset.mem_filter.mp hl).2
    have hsmall : |(f l:ℝ)|  ≤  ∑ n∈S,|(n:ℝ)| :=
      Finset.single_le_sum (f:=fun n : ℤ => |(n:ℝ)|) (fun _ _ => abs_nonneg _) hNS
    rw [hfR] at hsmall
    dsimp [J] at hlarge
    linarith
  have htail := hS T hdis
  have hFN : 0 ≤ ∑ n∈T,F n := Finset.sum_nonneg fun _ _ => by dsimp [F]; positivity
  rw [Real.norm_eq_abs,abs_of_nonneg hFN] at htail
  calc
    _  ≤  ∑ l∈B,F (f l) := by
      apply Finset.sum_le_sum
      intro l hl
      obtain ⟨hlN,hlbig⟩ := Finset.mem_filter.mp hl
      have hN : |(f l:ℝ)| ≤ (N:ℝ) := by
        rw [hfR,abs_le]
        constructor  <;> linarith only [show (j:ℝ) < N by exact_mod_cast Finset.mem_range.mp hj,
          show (l:ℝ) < N by exact_mod_cast Finset.mem_range.mp hlN,
          Nat.cast_nonneg (α:=ℝ) j,Nat.cast_nonneg (α:=ℝ) l]
      have H := hdec (f l) (hJ.trans_lt (by simpa [hfR] using hlbig)) hN
      simpa [F,hfR] using H
    _ = ∑ n∈T,F n := by
      unfold T
      rw [Finset.sum_image (fun a _ b _ hab => hf hab)]
    _  ≤  _ := htail.le


end
end Falconer
