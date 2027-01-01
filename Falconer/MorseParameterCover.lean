import Falconer.OffCapPartition
import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic

open Set Metric
open scoped ContDiff BigOperators
namespace Falconer

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [HasContDiffBump P] [ProperSpace P]

/-- Shrink any chart-ball cover to finitely many smooth weights, each
compactly supported strictly inside the corresponding original chart. -/
theorem exists_morse_parameter_partition {K : Set P} (hK : IsCompact K)
    (r : K → ℝ) (hr : ∀ x, 0 < r x) :
    ∃ (n : ℕ) (w : ℕ → P → ℝ),
      (∀ i, ContDiff ℝ ∞ (w i)) ∧
      (∀ i x, w i x ∈ Icc (0 : ℝ) 1) ∧
      (∀ i < n, ∃ x : K, HasCompactSupport (w i) ∧ tsupport (w i) ⊆ ball x.1 (r x)) ∧
      ∀ x ∈ K, ∑ i ∈ Finset.range n, w i x = 1 := by
  classical
  have hcover : K ⊆ ⋃ z : K, ball z.1 (r z / 4) := by
    intro x hx
    exact mem_iUnion.mpr ⟨⟨x,hx⟩, mem_ball_self (by have := hr ⟨x,hx⟩; positivity)⟩
  obtain ⟨s, hs⟩ := hK.elim_finite_subcover
    (fun z : K => ball z.1 (r z / 4)) (fun _ => isOpen_ball) hcover
  let l := s.toList
  let β (z : K) : ContDiffBump z.1 :=
    ⟨r z / 4, r z / 2, by have := hr z; positivity, by linarith [hr z]⟩
  let χ (i : ℕ) : P → ℝ := if h : i < l.length then ⇑(β l[i]) else 0
  have hχ (i : ℕ) : ContDiff ℝ ∞ (χ i) := by
    by_cases hi : i < l.length
    · simpa [χ,hi] using (β l[i]).contDiff
    · rw [show χ i = 0 by simp [χ,hi]]; exact contDiff_const
  have hb (i : ℕ) (x : P) : χ i x ∈ Icc (0 : ℝ) 1 := by
    by_cases hi : i < l.length
    · simpa [χ,hi] using
        (show β l[i] x ∈ Icc (0 : ℝ) 1 from ⟨(β l[i]).nonneg,(β l[i]).le_one⟩)
    · simp [χ,hi]
  refine ⟨l.length, offCapPartitionWeight χ, fun i => contDiff_offCapPartitionWeight χ i _ hχ,
    fun i x => offCapPartitionWeight_bounds χ i x (fun j => hb j x), ?_, ?_⟩
  · intro i hi
    let z : K := l[i]
    have hsub : tsupport (offCapPartitionWeight χ i) ⊆ closedBall z.1 (r z / 2) := by
      calc
        _ ⊆ tsupport (χ i) := closure_mono (support_offCapPartitionWeight_subset χ i)
        _ = _ := by rw [show χ i = ⇑(β z) by simp [χ,hi,z], (β z).tsupport_eq]
    refine ⟨z, (isCompact_closedBall _ _).of_isClosed_subset isClosed_closure hsub, ?_⟩
    exact hsub.trans (closedBall_subset_ball (by linarith [hr z]))
  · intro x hx
    apply sum_offCapPartitionWeight_eq_one χ
    obtain ⟨z,hz⟩ := mem_iUnion.mp (hs hx)
    obtain ⟨hzs,hzb⟩ := mem_iUnion.mp hz
    have hzl : z ∈ l := by simpa [l] using hzs
    obtain ⟨i,hi,he⟩ := List.mem_iff_getElem.mp hzl
    refine ⟨i,hi,?_⟩
    rw [show χ i = ⇑(β l[i]) by simp [χ,hi], he]
    exact (β z).one_of_mem_closedBall (ball_subset_closedBall hzb)

theorem exists_morse_parameter_partition_open {K : Set P} (hK : IsCompact K)
    (U : K → Set P) (hU : ∀ x, IsOpen (U x)) (hx : ∀ x : K, x.1 ∈ U x) :
    ∃ (n : ℕ) (w : ℕ → P → ℝ),
      (∀ i, ContDiff ℝ ∞ (w i)) ∧
      (∀ i x, w i x ∈ Icc (0 : ℝ) 1) ∧
      (∀ i < n, ∃ z : K, HasCompactSupport (w i) ∧ tsupport (w i) ⊆ U z) ∧
      ∀ x ∈ K, ∑ i ∈ Finset.range n, w i x = 1 := by
  choose r hr hsub using fun z : K => Metric.isOpen_iff.mp (hU z) z.1 (hx z)
  obtain ⟨n,w,hs,hb,hk,hcover⟩ := exists_morse_parameter_partition hK r hr
  refine ⟨n,w,hs,hb,?_,hcover⟩
  intro i hi
  obtain ⟨z,hcompact,hsupport⟩ := hk i hi
  exact ⟨z,hcompact, hsupport.trans (hsub z)⟩

end Falconer
