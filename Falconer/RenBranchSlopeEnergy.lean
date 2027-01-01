import Mathlib.Data.Real.Sqrt
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic

namespace Falconer
noncomputable section
open Classical Finset
open scoped BigOperators

/-- Exact length-weighted slope average in one original scale block. -/
def renBranchSlopeMean {ι : Type*} (I : Finset ι) (l v : ι→ℝ) : ℝ :=
  (∑ i∈I,l i*v i)/(∑ i∈I,l i)

/-- Exact variance energy after splitting a block. Both sides retain
the same original length and original slope. -/
theorem renBranchSlope_variance {ι : Type*} (I : Finset ι) (l v : ι→ℝ)
    (hL : 0<∑ i∈I,l i) :
    let a := renBranchSlopeMean I l v
    ∑ i∈I,l i*(v i-a)^2 =
      (∑ i∈I,l i*(v i)^2)-(∑ i∈I,l i)*a^2 := by
  dsimp only
  let a := renBranchSlopeMean I l v
  have hMean : (∑ i∈I,l i)*a=∑ i∈I,l i*v i := by
    unfold a renBranchSlopeMean
    field_simp [hL.ne']
  calc
    _ = ∑ i∈I,(l i*(v i)^2-2*a*(l i*v i)+a^2*l i) := by
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ = _ := by
      rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.mul_sum,←Finset.mul_sum,←hMean]
      ring

/-- A prefix-chord deviation of size ε times the block length consumes
at least ε² times that length in variance energy. No distributional
or differentiability premise enters this finite estimate. -/
theorem renBranchSlope_deviation_energy {ι : Type*} (I J : Finset ι) (l v : ι→ℝ)
    (hJI : J⊆I) (hl : ∀ i∈I,0≤l i) (hL : 0<∑ i∈I,l i)
    (ε : ℝ) (hε : 0≤ε)
    (hdev : ε*(∑ i∈I,l i)≤|∑ i∈J,l i*(v i-renBranchSlopeMean I l v)|) :
    ε^2*(∑ i∈I,l i) ≤
      (∑ i∈I,l i*(v i)^2)-(∑ i∈I,l i)*(renBranchSlopeMean I l v)^2 := by
  let a := renBranchSlopeMean I l v
  let L := ∑ i∈I,l i
  let E := ∑ i∈I,l i*(v i-a)^2
  have hE : 0≤E := Finset.sum_nonneg (fun i hi=>mul_nonneg (hl i hi) (sq_nonneg _))
  have hJ0 : 0≤∑ i∈J,l i := Finset.sum_nonneg (fun i hi=>hl i (hJI hi))
  have hJE : 0≤∑ i∈J,l i*(v i-a)^2 :=
    Finset.sum_nonneg (fun i hi=>mul_nonneg (hl i (hJI hi)) (sq_nonneg _))
  have hLJ : ∑ i∈J,l i≤L := Finset.sum_le_sum_of_subset_of_nonneg hJI (fun i hi _=>hl i hi)
  have hEJ : ∑ i∈J,l i*(v i-a)^2≤E :=
    Finset.sum_le_sum_of_subset_of_nonneg hJI (fun i hi _=>mul_nonneg (hl i hi) (sq_nonneg _))
  have hCS := Finset.sum_mul_sq_le_sq_mul_sq J (fun i=>Real.sqrt (l i)) (fun i=>Real.sqrt (l i)*(v i-a))
  have h₁ : ∑ i∈J,Real.sqrt (l i)*(Real.sqrt (l i)*(v i-a))=
      ∑ i∈J,l i*(v i-a) := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [←mul_assoc,Real.mul_self_sqrt (hl i (hJI hi))]
  have h₂ : ∑ i∈J,(Real.sqrt (l i))^2=∑ i∈J,l i := by
    apply Finset.sum_congr rfl
    intro i hi
    exact Real.sq_sqrt (hl i (hJI hi))
  have h₃ : ∑ i∈J,(Real.sqrt (l i)*(v i-a))^2=∑ i∈J,l i*(v i-a)^2 := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [mul_pow,Real.sq_sqrt (hl i (hJI hi))]
  rw [h₁,h₂,h₃] at hCS
  have hsq := pow_le_pow_left₀ (mul_nonneg hε hL.le) hdev 2
  rw [sq_abs] at hsq
  have hh : (ε*L)^2≤L*E := hsq.trans (hCS.trans (mul_le_mul hLJ hEJ hJE hL.le))
  have hfinal : ε^2*L≤E := by
    apply (le_of_mul_le_mul_left _ hL)
    convert hh using 1 <;> ring
  exact hfinal.trans_eq (renBranchSlope_variance I l v hL)

/-- Total depth spent on bad nonlinear blocks is bounded by the
increase of slope energy. The block-wise estimates above feed this
lemma without any independence premise. -/
theorem renBranchSlope_bad_depth {ι : Type*} (I B : Finset ι) (l E : ι→ℝ)
    (hB : B⊆I) (hE : ∀ i∈I,0≤E i) (ε : ℝ) (hε : 0<ε)
    (hbad : ∀ i∈B,ε^2*l i≤E i) :
    ε^2*(∑ i∈B,l i)≤∑ i∈I,E i := by
  rw [Finset.mul_sum]
  exact (Finset.sum_le_sum hbad).trans (Finset.sum_le_sum_of_subset_of_nonneg hB (fun i hi _=>hE i hi))

/-- A bounded increasing energy sequence has a refinement round with
arbitrarily small energy increase. Thus a fixed number of dyadic
refinements suffices to find small total bad length. -/
theorem renBranchSlope_small_increment (E : ℕ→ℝ) (m : ℕ) (C : ℝ)
    (hm : 0<m) (hE0 : 0≤E 0) (hEm : E m≤C) :
    ∃ i < m, E (i+1)-E i≤C/m := by
  by_contra! hn
  have htel (n:ℕ) : ∑ i∈Finset.range n,(E (i+1)-E i)=E n-E 0 := by
    induction n with
    | zero => simp
    | succ m ih => rw [Finset.sum_range_succ,ih]; ring
  have hs : ∑ i∈Finset.range m,C/(m:ℝ) <
      ∑ i∈Finset.range m,(E (i+1)-E i) := by
    apply Finset.sum_lt_sum_of_nonempty (Finset.nonempty_range_iff.mpr hm.ne')
    intro i hi
    exact hn i (Finset.mem_range.mp hi)
  have hm' : 0<(m:ℝ) := by exact_mod_cast hm
  rw [htel m,Finset.sum_const,Finset.card_range,nsmul_eq_mul,←mul_div_assoc,mul_div_cancel_left₀ _ hm'.ne'] at hs
  linarith

end
end Falconer
