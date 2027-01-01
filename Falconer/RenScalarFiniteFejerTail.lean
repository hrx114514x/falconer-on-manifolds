import Falconer.RenScalarFiniteFejerDense
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Normed.Group.InfiniteSum

namespace Falconer
noncomputable section
open Finset Set
open scoped BigOperators ComplexConjugate
open Classical
set_option maxHeartbeats 2000000
variable {ι : Type*} [Fintype ι]

/-- Pure finite convolution of a probability law: all tuples are
actual original law indices. -/
def renFiniteSumWeight (w : ι→ℝ) (m : ℕ) (f : Fin m→ι) : ℝ :=
  ∏ i,w (f i)

def renFiniteSumValue (x : ι→ℝ) (m : ℕ) (f : Fin m→ι) : ℝ :=
  ∑ i,x (f i)

theorem renFiniteSumWeight_nonneg (w : ι→ℝ) (hw : ∀ i,0 ≤ w i) (m : ℕ) (f : Fin m→ι) :
    0 ≤ renFiniteSumWeight w m f :=
  Finset.prod_nonneg fun i _ => hw (f i)

theorem renFiniteSumWeight_total (w : ι→ℝ) (hw : ∑ i,w i=1) (m : ℕ) :
    (∑ f,renFiniteSumWeight w m f)=1 := by
  unfold renFiniteSumWeight
  rw [← Fintype.sum_pow,hw,one_pow]

theorem renRealPhase_sum {κ : Type*} (F : Finset κ) (f : κ→ℝ) :
    renRealPhase (∑ i∈F,f i)=∏ i∈F,renRealPhase (f i) := by
  induction F using Finset.induction_on with
  | empty => simp [renRealPhase]
  | @insert a F ha ih =>
      rw [Finset.sum_insert ha,Finset.prod_insert ha,renRealPhase_add,ih]

/-- Exact Fourier factorization for all finite convolution sums. -/
theorem renFiniteChar_sum_power (w x : ι→ℝ) (m : ℕ) (ξ : ℝ) :
    renFiniteChar (renFiniteSumWeight w m) (renFiniteSumValue x m) ξ =
      (renFiniteChar w x ξ)^m := by
  unfold renFiniteChar renFiniteSumWeight renFiniteSumValue
  rw [Fintype.sum_pow]
  apply Finset.sum_congr rfl
  intro f _
  rw [Finset.mul_sum,renRealPhase_sum]
  push_cast
  rw [Finset.prod_mul_distrib]

/-- Integrable polynomial decay yields a single fixed row-tail cutoff,
uniform in all finite frequency grids and all finite laws. -/
theorem renFiniteFejer_decay_cutoff {C p J₀ : ℝ} (hC : 0 ≤ C) (hp : 1 < p) (hJ₀ : 0 ≤ J₀) :
    ∃ J : ℝ, J₀ ≤ J ∧ 1 ≤ J ∧
      ∀ (w x : ι→ℝ) (N : ℕ),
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
  intro w x N hdec j hj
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

/-- Polynomial angular-frequency decay on the finite grid yields
a genuine dense support-difference interval. The remaining deep
input is precisely the polynomial Fourier bound in hdec. -/
theorem renFiniteFejer_dense_from_decay {C p J₀ : ℝ} (hC : 0 ≤ C) (hp : 1 < p) (hJ₀ : 0 ≤ J₀) :
    ∃ J : ℝ, J₀ ≤ J ∧ 1 ≤ J ∧
      ∀ (w x : ι→ℝ) (N : ℕ), 0 < N →
      (∀ n : ℤ, J₀ < |(n:ℝ)| → |(n:ℝ)| ≤ (N:ℝ) →
        ‖renFiniteChar w x n‖^2 ≤ C*|(n:ℝ)|^(-p)) →
      (∀ i,0 ≤ w i) → (∑ i,w i)=1 →
      ∀ t ρ : ℝ, J*|t| ≤ Real.pi/2 → 0 < ρ →
        Real.pi^2/((N:ℝ)*ρ^2) ≤ 1/4 →
        (∀ i j, |t-(x i-x j)| ≤ Real.pi) →
        ∃ i j : ι, |t-(x i-x j)| ≤ ρ := by
  obtain ⟨J,hJ,hJ1,hTail⟩ := renFiniteFejer_decay_cutoff (ι:=ι) hC hp hJ₀
  refine ⟨J,hJ,hJ1,?_⟩
  intro w x N hN hdec hw ht t ρ hJt hρ hsmall hwrap
  exact renFiniteFejer_support_dense w x N hN (by linarith) hJt hρ hsmall hw ht hwrap (hTail w x N hdec)

end
end Falconer
