import Mathlib.MeasureTheory.Measure.Dirac
import Mathlib.Tactic

open scoped BigOperators ENNReal
open Set MeasureTheory
namespace Falconer

noncomputable def frostmanChildMass {ι : Type*} (s : Finset ι) (c : ι → ℝ)
    (m : ℝ) (i : ι) : ℝ :=
  if (∑ j ∈ s, c j) = 0 then 0 else (m / (∑ j ∈ s, c j)) * c i

theorem frostmanChildMass_nonneg_le {ι : Type*} (s : Finset ι) (c : ι → ℝ)
    {m : ℝ} (hm : 0 ≤ m) (hmc : m ≤ ∑ j ∈ s, c j) {i : ι} (hi : 0 ≤ c i) :
    0 ≤ frostmanChildMass s c m i ∧ frostmanChildMass s c m i ≤ c i := by
  unfold frostmanChildMass
  split_ifs with h
  · exact ⟨le_rfl,hi⟩
  · have hp : 0 < ∑ j ∈ s, c j := lt_of_le_of_ne (hm.trans hmc) (Ne.symm h)
    exact ⟨mul_nonneg (div_nonneg hm hp.le) hi,
      mul_le_of_le_one_left hi ((div_le_one hp).2 hmc)⟩

theorem sum_frostmanChildMass {ι : Type*} (s : Finset ι) (c : ι → ℝ)
    {m : ℝ} (hm : 0 ≤ m) (hmc : m ≤ ∑ j ∈ s, c j) :
    ∑ i ∈ s, frostmanChildMass s c m i = m := by
  by_cases h : ∑ j ∈ s, c j = 0
  · have hm0 : m = 0 := le_antisymm (h ▸ hmc) hm
    simp [frostmanChildMass,h,hm0]
  · simp only [frostmanChildMass,if_neg h,← Finset.mul_sum]
    exact div_mul_cancel₀ _ h

noncomputable def frostmanAtom {X : Type*} [MeasurableSpace X] (x : X) (m : ℝ) :
    Measure X :=
  ENNReal.ofReal m • Measure.dirac x

theorem frostmanAtom_apply {X : Type*} [MeasurableSpace X]
    {x : X} {m : ℝ} {A : Set X} (hA : MeasurableSet A) :
    frostmanAtom x m A = A.indicator (fun _ ↦ ENNReal.ofReal m) x := by
  classical
  rw [frostmanAtom,Measure.smul_apply,Measure.dirac_apply' _ hA]
  by_cases h : x ∈ A <;> simp [h]

theorem frostmanAtom_carried {X : Type*} [MeasurableSpace X]
    {x : X} {m : ℝ} {A : Set X} (hA : MeasurableSet A) (hx : x ∈ A) :
    frostmanAtom x m Aᶜ = 0 := by
  classical
  rw [frostmanAtom_apply hA.compl]
  simp [hx]

noncomputable def frostmanMeasureSum {X ι : Type*} [MeasurableSpace X]
    (s : Finset ι) (μ : ι → Measure X) : Measure X := ∑ i ∈ s, μ i

theorem frostmanMeasureSum_univ {X ι : Type*} [MeasurableSpace X]
    (s : Finset ι) (μ : ι → Measure X) (c : ι → ℝ) {m : ℝ}
    (hm : 0 ≤ m) (hmc : m ≤ ∑ j ∈ s, c j)
    (hc : ∀ i ∈ s, 0 ≤ c i)
    (hμ : ∀ i ∈ s, μ i univ = ENNReal.ofReal (frostmanChildMass s c m i)) :
    frostmanMeasureSum s μ univ = ENNReal.ofReal m := by
  rw [frostmanMeasureSum,Measure.finset_sum_apply]
  rw [← sum_frostmanChildMass s c hm hmc, ENNReal.ofReal_sum_of_nonneg]
  · exact Finset.sum_congr rfl hμ
  · exact fun i hi ↦ (frostmanChildMass_nonneg_le s c hm hmc (hc i hi)).1

theorem frostmanMeasureSum_carried {X ι : Type*} [MeasurableSpace X]
    (s : Finset ι) (μ : ι → Measure X) {A : Set X}
    (h : ∀ i ∈ s, μ i Aᶜ = 0) :
    frostmanMeasureSum s μ Aᶜ = 0 := by
  rw [frostmanMeasureSum,Measure.finset_sum_apply]
  exact Finset.sum_eq_zero h

/-- The finite sum places exactly the child's mass in its cell when sibling
cells are disjoint. In particular, no boundary atom is counted twice. -/
theorem frostmanMeasureSum_apply_sibling {X ι : Type*} [MeasurableSpace X]
    (s : Finset ι) (μ : ι → Measure X) (A : ι → Set X)
    (hA : ∀ i ∈ s, MeasurableSet (A i))
    (hcar : ∀ i ∈ s, μ i (A i)ᶜ = 0)
    (hdis : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (A i) (A j))
    {i : ι} (hi : i ∈ s) :
    frostmanMeasureSum s μ (A i) = μ i univ := by
  classical
  rw [frostmanMeasureSum,Measure.finset_sum_apply]
  rw [Finset.sum_eq_single i]
  · have hsum := measure_add_measure_compl (μ := μ i) (hA i hi)
    simpa [hcar i hi] using hsum
  · intro j hj hji
    exact measure_mono_null (disjoint_left.mp (hdis i hi j hj hji.symm)) (hcar j hj)
  · exact fun h ↦ False.elim (h hi)

/-- A recursive trace of the allocation, retaining the children and their
budgets for later estimates at an intermediate dyadic depth. -/
inductive FrostmanAllocation {X ι : Type*} [MeasurableSpace X]
    (cells : ι → Set X) (children : ι → Finset ι) (cap : ℕ → ι → ℝ) :
    ℕ → ι → ℝ → Measure X → Prop where
  | leafZero (i : ι) : FrostmanAllocation cells children cap 0 i 0 0
  | leafPoint (i : ι) (m : ℝ) (x : X) (hx : x ∈ cells i) :
      FrostmanAllocation cells children cap 0 i m (frostmanAtom x m)
  | branch (k : ℕ) (i : ι) (m : ℝ) (μ : ι → Measure X)
      (h : ∀ j ∈ children i, FrostmanAllocation cells children cap k j
        (frostmanChildMass (children i) (cap k) m j) (μ j)) :
      FrostmanAllocation cells children cap (k+1) i m (frostmanMeasureSum (children i) μ)

/-- Recursive existence of finite atomic allocations in an abstract tree.
A node with positive budget has a point for the depth-zero Dirac; the
root budget is split proportionally to the children's capacity. -/
theorem exists_frostmanTreeAllocation {X ι : Type*} [MeasurableSpace X] [MeasurableSingletonClass X]
    (cells : ι → Set X) (children : ι → Finset ι) (cap : ℕ → ι → ℝ)
    (hsub : ∀ i j, j ∈ children i → cells j ⊆ cells i)
    (hn : ∀ k i, 0 ≤ cap k i)
    (hle : ∀ k i, cap (k+1) i ≤ ∑ j ∈ children i, cap k j)
    (hpoint : ∀ i, 0 < cap 0 i → (cells i).Nonempty) :
    ∀ k i (m : ℝ), 0 ≤ m → m ≤ cap k i →
      ∃ (μ : Measure X) (support : Finset X), μ univ = ENNReal.ofReal m ∧
        (↑support : Set X) ⊆ cells i ∧ μ (↑support : Set X)ᶜ = 0 ∧
        FrostmanAllocation cells children cap k i m μ := by
  classical
  intro k
  induction k with
  | zero =>
      intro i m hm hc
      by_cases hz : m = 0
      · subst m
        exact ⟨0,∅,by simp,by simp,by simp,FrostmanAllocation.leafZero i⟩
      · obtain ⟨x,hx⟩ := hpoint i ((lt_of_le_of_ne hm (Ne.symm hz)).trans_le hc)
        exact ⟨frostmanAtom x m,{x},by simp [frostmanAtom_apply MeasurableSet.univ],
          by simpa using hx, frostmanAtom_carried (by simp) (by simp),
          FrostmanAllocation.leafPoint i m x hx⟩
  | succ k ih =>
      classical
      intro i m hm hc
      have hh := hc.trans (hle k i)
      have hsuballoc (j : ι) :
          ∃ (μ : Measure X) (supp : Finset X),
            μ univ = ENNReal.ofReal (frostmanChildMass (children i) (cap k) m j) ∧
            (↑supp : Set X) ⊆ cells j ∧ μ (↑supp : Set X)ᶜ = 0 ∧
            FrostmanAllocation cells children cap k j
              (frostmanChildMass (children i) (cap k) m j) μ := by
        have h := frostmanChildMass_nonneg_le (children i) (cap k) hm hh (hn k j)
        exact ih j _ h.1 h.2
      choose μ S hμ using hsuballoc
      let K := (children i).biUnion S
      refine ⟨frostmanMeasureSum (children i) μ,K,
        frostmanMeasureSum_univ _ _ _ hm hh (fun j _ ↦ hn k j) (fun j _ ↦ (hμ j).1),?_,?_,
        FrostmanAllocation.branch k i m μ (fun j _ ↦ (hμ j).2.2.2)⟩
      · intro x hx
        obtain ⟨j,hj,hxj⟩ := Finset.mem_biUnion.mp (show x ∈ K from hx)
        exact hsub i j hj ((hμ j).2.1 hxj)
      · apply frostmanMeasureSum_carried
        intro j hj
        exact measure_mono_null (compl_subset_compl.mpr (by
          intro x hx
          exact Finset.mem_biUnion.mpr ⟨j,hj,hx⟩)) (hμ j).2.2.1

end Falconer
