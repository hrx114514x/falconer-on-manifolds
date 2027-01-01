import Mathlib.MeasureTheory.Measure.Decomposition.Lebesgue
import Mathlib.Topology.Order.IsLUB
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Tactic

/-! Countable decomposition into patches and a residual diffuse measure.
The family may be uncountable; no countability of the set of all smooth patches
is presumed. The only hypothesis is that each patch is measurable. -/
open Set MeasureTheory Filter Function
open scoped ENNReal Topology
namespace Falconer

variable {X : Type*} [MeasurableSpace X]

/-- A maximal-mass countable union of members of an arbitrary measurable family.
The residual restriction assigns zero mass to every member of the family. -/
theorem exists_maximal_patch_union (μ : Measure X) [IsFiniteMeasure μ]
    (F : Set (Set X)) (hF : ∀ A ∈ F, MeasurableSet A) :
    ∃ U : Set (Set X), U.Countable ∧ U ⊆ F ∧
      MeasurableSet (⋃₀ U) ∧
      ∀ A ∈ F, (μ.restrict (⋃₀ U)ᶜ) A = 0 := by
  classical
  let I := {U : Set (Set X) // U.Countable ∧ U ⊆ F}
  let f : I → ℝ≥0∞ := fun U => μ (⋃₀ U.1)
  have hn : (range f).Nonempty :=
    ⟨f ⟨∅, countable_empty, empty_subset _⟩, ⟨_, rfl⟩⟩
  obtain ⟨u, _, hu, huR⟩ := exists_seq_tendsto_sSup hn (OrderTop.bddAbove _)
  choose U hU using huR
  let W : Set (Set X) := ⋃ n, (U n).1
  have hWc : W.Countable := countable_iUnion (fun n => (U n).2.1)
  have hWf : W ⊆ F := by
    intro A hA
    obtain ⟨n, hn⟩ := mem_iUnion.mp hA
    exact (U n).2.2 hn
  have hWm : MeasurableSet (⋃₀ W) := MeasurableSet.sUnion hWc (fun A hA => hF A (hWf hA))
  have hsup : sSup (range f) ≤ μ (⋃₀ W) := by
    apply le_of_tendsto' hu
    intro n
    rw [← hU n]
    exact measure_mono (sUnion_mono (subset_iUnion (fun n => (U n).1) n))
  have hsup' : μ (⋃₀ W) ≤ sSup (range f) :=
    le_sSup (show μ (⋃₀ W) ∈ range f from ⟨⟨W,hWc,hWf⟩, rfl⟩)
  refine ⟨W,hWc,hWf,hWm,?_⟩
  intro A hA
  have hAc : ({A} ∪ W).Countable := (countable_singleton A).union hWc
  have hAf : {A} ∪ W ⊆ F := union_subset (singleton_subset_iff.mpr hA) hWf
  have hh : μ (A ∪ ⋃₀ W) ≤ μ (⋃₀ W) := by
    apply le_trans _ hsup
    apply le_sSup
    exact ⟨⟨{A} ∪ W,hAc,hAf⟩, by simp [f,sUnion_union]⟩
  have hdiff : μ (A \ ⋃₀ W) = 0 := by
    have heq : μ ((A \ ⋃₀ W) ∪ ⋃₀ W) = μ (A \ ⋃₀ W) + μ (⋃₀ W) :=
      measure_union disjoint_sdiff_left hWm
    rw [diff_union_self] at heq
    have hle : μ (A \ ⋃₀ W) + μ (⋃₀ W) ≤ μ (⋃₀ W) := heq ▸ hh
    have hh' := ENNReal.toReal_mono (measure_ne_top μ (⋃₀ W)) hle
    rw [ENNReal.toReal_add (measure_ne_top μ _) (measure_ne_top μ _)] at hh'
    exact (ENNReal.toReal_eq_zero_iff _).mp (le_antisymm (by linarith) ENNReal.toReal_nonneg) |>.resolve_right (measure_ne_top μ _)
  rw [Measure.restrict_apply (hF A hA)]
  simpa [diff_eq] using hdiff

/-- Disjointize a countable patch cover, preserving the original restricted
measure and including the uncharged residual as a separate term. -/
theorem exists_patch_measure_decomposition (μ : Measure X) [IsFiniteMeasure μ]
    (F : Set (Set X)) (hF : ∀ A ∈ F, MeasurableSet A) :
    ∃ P : ℕ → Set X, (∀ n, P n ∈ F ∨ P n = ∅) ∧
      (∀ n, MeasurableSet (P n)) ∧
      (∀ n, disjointed P n ⊆ P n) ∧
      Pairwise (Disjoint on disjointed P) ∧
      (∀ A ∈ F, (μ.restrict (⋃ n, P n)ᶜ) A = 0) ∧
      μ = μ.restrict (⋃ n, P n)ᶜ + Measure.sum (fun n => μ.restrict (disjointed P n)) := by
  classical
  obtain ⟨U,hUc,hUF,hUm,hUr⟩ := exists_maximal_patch_union μ F hF
  have hc : (U ∪ {∅}).Countable := hUc.union (countable_singleton _)
  have hn : (U ∪ {∅}).Nonempty := ⟨∅, Or.inr rfl⟩
  obtain ⟨P,hP⟩ := hc.exists_eq_range hn
  have hPmem : ∀ n, P n ∈ F ∨ P n = ∅ := by
    intro n
    have h : P n ∈ U ∪ {∅} := by rw [hP]; exact mem_range_self _
    exact h.elim (fun h => Or.inl (hUF h)) Or.inr
  have hm : ∀ n, MeasurableSet (P n) := fun n =>
    (hPmem n).elim (hF _) (fun h => h ▸ MeasurableSet.empty)
  have heq : (⋃ n, P n) = ⋃₀ U := by
    rw [← sUnion_range, ← hP, sUnion_union]
    simp
  refine ⟨P,hPmem,hm,disjointed_subset P,disjoint_disjointed P,?_,?_⟩
  · rw [heq]
    exact hUr
  · have hd := Measure.restrict_iUnion (μ := μ) (disjoint_disjointed P)
        (MeasurableSet.disjointed hm)
    rw [iUnion_disjointed] at hd
    rw [← hd, Measure.restrict_compl_add_restrict (MeasurableSet.iUnion hm)]

/-- The four pairs of cases (residual/residual, residual/patch,
patch/residual, patch/patch) suffice to prove absolute continuity of the
original distance pushforward after the actual countable decomposition. -/
theorem patch_product_map_glue {Y Z : Type*} [MeasurableSpace Y] [MeasurableSpace Z]
    (μ μ₀ : Measure X) (ν ν₀ : Measure Y)
    (μp : ℕ → Measure X) (νp : ℕ → Measure Y)
    [SFinite μ₀] [SFinite ν₀] [∀ i, SFinite (μp i)] [∀ j, SFinite (νp j)]
    (hμ : μ = μ₀ + Measure.sum μp) (hν : ν = ν₀ + Measure.sum νp)
    (D : X × Y → Z) (hD : Measurable D) (ω : Measure Z)
    (h00 : (μ₀.prod ν₀).map D ≪ ω)
    (h01 : ∀ j, (μ₀.prod (νp j)).map D ≪ ω)
    (h10 : ∀ i, ((μp i).prod ν₀).map D ≪ ω)
    (h11 : ∀ i j, ((μp i).prod (νp j)).map D ≪ ω) :
    (μ.prod ν).map D ≪ ω := by
  refine Measure.AbsolutelyContinuous.mk ?_
  intro A hA h0
  have hA' := hD hA
  rw [Measure.map_apply hD hA, hμ, hν, Measure.prod_add, Measure.add_prod,
     Measure.add_prod, Measure.prod_sum_right, Measure.prod_sum_left, Measure.prod_sum]
  have h00' : (μ₀.prod ν₀) (D ⁻¹' A) = 0 := by
    simpa only [Measure.map_apply hD hA] using h00 h0
  have h01' : ∀ j, (μ₀.prod (νp j)) (D ⁻¹' A) = 0 := fun j => by
    simpa only [Measure.map_apply hD hA] using h01 j h0
  have h10' : ∀ i, ((μp i).prod ν₀) (D ⁻¹' A) = 0 := fun i => by
    simpa only [Measure.map_apply hD hA] using h10 i h0
  have h11' : ∀ i j, ((μp i).prod (νp j)) (D ⁻¹' A) = 0 := fun i j => by
    simpa only [Measure.map_apply hD hA] using h11 i j h0
  simp only [Measure.add_apply, Measure.sum_apply _ hA', h00', h01', h10', h11', tsum_zero, add_zero]

end Falconer
