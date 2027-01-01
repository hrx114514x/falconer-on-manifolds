import Falconer.FrostmanAtoms

/-! Truncate an arbitrary deeper allocation at a fixed spatial level.
Only level cells that intersect the testing set contribute to the bound. -/
open Set MeasureTheory
open scoped ENNReal BigOperators
namespace Falconer

variable {X ι : Type*} [MeasurableSpace X]
  {cells : ι → Set X} {children : ι → Finset ι} {cap : ℕ → ι → ℝ}

theorem FrostmanAllocation.univ_and_carried
    (hcell : ∀ i, MeasurableSet (cells i))
    (hsub : ∀ i j, j ∈ children i → cells j ⊆ cells i)
    (hn : ∀ k i, 0 ≤ cap k i)
    (hrec : ∀ k i, cap (k+1) i ≤ ∑ j ∈ children i, cap k j)
    {k i m μ} (h : FrostmanAllocation cells children cap k i m μ)
    (hm : 0 ≤ m) (hmb : m ≤ cap k i) :
    μ univ = ENNReal.ofReal m ∧ μ (cells i)ᶜ = 0 := by
  induction h with
  | leafZero i => simp
  | leafPoint i m x hx =>
    exact ⟨by simp [frostmanAtom_apply MeasurableSet.univ], frostmanAtom_carried (hcell i) hx⟩
  | branch k i m μ h ih =>
    have hb := hmb.trans (hrec k i)
    have H (j : ι) (hj : j ∈ children i) :=
      frostmanChildMass_nonneg_le (children i) (cap k) hm hb (hn k j)
    have J (j : ι) (hj : j ∈ children i) := ih j hj (H j hj).1 (H j hj).2
    exact ⟨frostmanMeasureSum_univ _ _ _ hm hb (fun j _ ↦ hn k j) (fun j hj ↦ (J j hj).1),
      frostmanMeasureSum_carried _ _ (fun j hj ↦
        measure_mono_null (compl_subset_compl.mpr (hsub i j hj)) (J j hj).2)⟩

noncomputable def frostmanLevelCost (children : ι → Finset ι)
    (cost : ι → ℝ≥0∞) : ℕ → ι → ℝ≥0∞
  | 0, i => cost i
  | n+1, i => ∑ j ∈ children i, frostmanLevelCost children cost n j

/-- A test set is bounded by the sum of the budgets of the level cells it
intersects, independently of how many further levels are allocated. -/
theorem FrostmanAllocation.measure_le_levelCost
    (hcell : ∀ i, MeasurableSet (cells i))
    (hsub : ∀ i j, j ∈ children i → cells j ⊆ cells i)
    (hn : ∀ k i, 0 ≤ cap k i)
    (hrec : ∀ k i, cap (k+1) i ≤ ∑ j ∈ children i, cap k j)
    (B : Set X) (budget : ι → ℝ≥0∞)
    (hbudget : ∀ k i, ENNReal.ofReal (cap k i) ≤ budget i) :
    ∀ n k, n ≤ k → ∀ {i m μ}, FrostmanAllocation cells children cap k i m μ →
      0 ≤ m → m ≤ cap k i →
      μ B ≤ frostmanLevelCost children
        (fun i ↦ by classical exact if (B ∩ cells i).Nonempty then budget i else 0) n i := by
  classical
  intro n
  induction n with
  | zero =>
    intro k _ i m μ h hm hmb
    obtain ⟨hu,hc⟩ := h.univ_and_carried hcell hsub hn hrec hm hmb
    rw [frostmanLevelCost]
    split_ifs with hhit
    · exact (measure_mono (subset_univ B)).trans (by rw [hu]; exact (ENNReal.ofReal_le_ofReal hmb).trans (hbudget k i))
    · have hsub' : B ⊆ (cells i)ᶜ := by
        intro x hx hy
        exact hhit ⟨x,hx,hy⟩
      exact (measure_mono hsub').trans hc.le
  | succ n ih =>
    intro k hnk i m μ h hm hmb
    cases k with
    | zero => omega
    | succ k =>
      cases h with
      | branch k i m ν h =>
        have h' : n ≤ k := Nat.le_of_succ_le_succ hnk
        have hb := hmb.trans (hrec k i)
        rw [frostmanMeasureSum,Measure.finset_sum_apply,frostmanLevelCost]
        apply Finset.sum_le_sum
        intro j hj
        have hj' := frostmanChildMass_nonneg_le (children i) (cap k) hm hb (hn k j)
        exact ih k h' (h j hj) hj'.1 hj'.2

end Falconer
