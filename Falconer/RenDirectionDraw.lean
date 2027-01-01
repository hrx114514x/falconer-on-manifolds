import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.Tactic

/-! Measurable finite first-success selection and empirical incidence capture.
The original spatial measure is not renormalized at the sampling step. -/
open Set MeasureTheory
open scoped ENNReal BigOperators
namespace Falconer
noncomputable section

variable {X Y Ω : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Ω]

/-- The earliest successful list among a finite ordered list of candidates. -/
def renFirstCell {n : ℕ} (E : Fin n → Set Y) (i : Fin n) : Set Y :=
  E i \ ⋃ j : Fin n, if j < i then E j else ∅

theorem renFirstCell_measurable {n : ℕ} (E : Fin n → Set Y)
    (hE : ∀ i, MeasurableSet (E i)) (i : Fin n) :
    MeasurableSet (renFirstCell E i) := by
  apply (hE i).diff
  apply MeasurableSet.iUnion
  intro j
  split
  · exact hE j
  · exact MeasurableSet.empty

theorem renFirstCell_pairwise {n : ℕ} (E : Fin n → Set Y) :
    Pairwise (fun i j => Disjoint (renFirstCell E i) (renFirstCell E j)) := by
  intro i j hij
  rw [Set.disjoint_left]
  intro y hi hj
  rcases lt_or_gt_of_ne hij with h | h
  · exact hj.2 (mem_iUnion.mpr ⟨i, by simpa [h] using hi.1⟩)
  · exact hi.2 (mem_iUnion.mpr ⟨j, by simpa [h] using hj.1⟩)

theorem renFirstCell_cover {n : ℕ} (E : Fin n → Set Y) :
    (⋃ i, renFirstCell E i) = ⋃ i, E i := by
  classical
  ext y
  constructor
  · intro hy
    obtain ⟨i, hi⟩ := mem_iUnion.mp hy
    exact mem_iUnion.mpr ⟨i, hi.1⟩
  · intro hy
    obtain ⟨i, hi⟩ := mem_iUnion.mp hy
    let s : Finset (Fin n) := Finset.univ.filter (fun j => y ∈ E j)
    have hs : s.Nonempty := ⟨i, by simp [s, hi]⟩
    let j := s.min' hs
    have hj : y ∈ E j := (Finset.mem_filter.mp (Finset.min'_mem s hs)).2
    apply mem_iUnion.mpr
    refine ⟨j, hj, ?_⟩
    intro hbad
    obtain ⟨k, hk⟩ := mem_iUnion.mp hbad
    by_cases hkj : k < j
    · have hks : k ∈ s := by simpa [s, hkj] using hk
      exact (not_lt_of_ge (Finset.min'_le _ _ hks)) hkj
    · simpa [hkj] using hk

/-- Jointly measurable incidence of the earliest successful list and the
original spatial point; no measurable selection theorem is needed. -/
def renSelectedRelation {n : ℕ} (E : Fin n → Set Y)
    (C : Fin n → Set (Y × X)) : Set (Y × X) :=
  ⋃ i, (Prod.fst ⁻¹' renFirstCell E i) ∩ C i

theorem renSelectedRelation_measurable {n : ℕ} (E : Fin n → Set Y)
    (C : Fin n → Set (Y × X)) (hE : ∀ i, MeasurableSet (E i))
    (hC : ∀ i, MeasurableSet (C i)) :
    MeasurableSet (renSelectedRelation E C) :=
  MeasurableSet.iUnion fun i =>
    ((renFirstCell_measurable E hE i).preimage measurable_fst).inter (hC i)

theorem renSelectedRelation_fibre {n : ℕ} (E : Fin n → Set Y)
    (C : Fin n → Set (Y × X)) {i : Fin n} {y : Y} (hy : y ∈ renFirstCell E i) :
    (fun x : X => (y,x)) ⁻¹' renSelectedRelation E C =
      (fun x : X => (y,x)) ⁻¹' C i := by
  ext x
  constructor
  · intro hx
    obtain ⟨j, hj⟩ := mem_iUnion.mp hx
    have hij : i = j := by
      by_contra h
      exact Set.disjoint_left.mp (renFirstCell_pairwise E h) hy hj.1
    simpa [← hij] using hj.2
  · intro hx
    exact mem_iUnion.mpr ⟨i, hy, hx⟩

def renIncidence (R : Set (Y × X)) : Y × X → ℝ≥0∞ :=
  R.indicator (fun _ => 1)

theorem renIncidence_measurable {R : Set (Y × X)} (hR : MeasurableSet R) :
    Measurable (renIncidence R) := measurable_const.indicator hR

theorem renIncidence_le_one (R : Set (Y × X)) (p : Y × X) :
    renIncidence R p ≤ 1 := by
  classical
  by_cases h : p ∈ R <;> simp [renIncidence,h]

/-- Bounded average outside an exceptional event. -/
theorem ren_draw_exists (ν : Measure Ω) [IsFiniteMeasure ν]
    (hν : ν univ ≤ 1) (G : Set Ω) (hG : MeasurableSet G)
    (g : Ω → ℝ≥0∞) (hg : ∀ ω, g ω ≤ 1) {a c : ℝ≥0∞}
    (ha : a ≤ ∫⁻ ω, g ω ∂ν) (hslack : c + ν Gᶜ < a) :
    ∃ ω ∈ G, c ≤ g ω := by
  classical
  by_contra! hbad
  have hpoint : ∀ ω, g ω ≤ c + Gᶜ.indicator (fun _ => (1 : ℝ≥0∞)) ω := by
    intro ω
    by_cases h : ω ∈ G
    · simpa [h] using (hbad ω h).le
    · simp [h]
      exact (hg ω).trans (le_add_self)
  have hbound : (∫⁻ ω, g ω ∂ν) ≤ c + ν Gᶜ := by
    calc
      _ ≤ ∫⁻ ω, c + Gᶜ.indicator (fun _ => (1 : ℝ≥0∞)) ω ∂ν := lintegral_mono hpoint
      _ = c * ν univ + ν Gᶜ := by
        rw [lintegral_add_left measurable_const, lintegral_const, lintegral_indicator_const hG.compl, one_mul]
      _ ≤ c + ν Gᶜ := add_le_add_right (mul_le_of_le_one_right' hν) _
  exact (not_lt_of_ge (ha.trans hbound)) hslack

/-- High occupancy has positive original mass by boundedness of the average. -/
theorem ren_rich_mass (α : Measure X) [IsFiniteMeasure α]
    (hα : α univ ≤ 1) (g : X → ℝ≥0∞) (hgm : Measurable g)
    (hg : ∀ x, g x ≤ 1) {a c b : ℝ≥0∞}
    (ha : a ≤ ∫⁻ x, g x ∂α) (hslack : c+b < a) :
    b ≤ α {x | c ≤ g x} := by
  classical
  by_contra! h
  let S := {x | c ≤ g x}
  have hS : MeasurableSet S := measurableSet_le measurable_const hgm
  have hex := ren_draw_exists α hα Sᶜ hS.compl g hg ha
    (c := c) (by simpa [S] using (lt_of_le_of_lt (add_le_add_left h.le c) hslack))
  obtain ⟨x,hx,hx'⟩ := hex
  exact hx hx'


/-- A weighted empirical draw. Equal weights are obtained by taking
each weight to be the inverse of the positive sample size. -/
def renEmpirical {n : ℕ} (R : Set (Y × X))
    (w : Fin n → ℝ≥0∞) (L : Fin n → Ω → Y) (ω : Ω) (x : X) : ℝ≥0∞ :=
  ∑ i, w i * renIncidence R (L i ω,x)

theorem renEmpirical_le_one {n : ℕ} (R : Set (Y × X))
    (w : Fin n → ℝ≥0∞) (hw : ∑ i, w i = 1)
    (L : Fin n → Ω → Y) (ω : Ω) (x : X) :
    renEmpirical R w L ω x ≤ 1 := by
  calc
    _ ≤ ∑ i, w i * 1 := Finset.sum_le_sum fun i _ =>
      mul_le_mul_left' (renIncidence_le_one R _) _
    _ = 1 := by simpa using hw

theorem renEmpirical_measurable {n : ℕ} (R : Set (Y × X))
    (hR : MeasurableSet R) (w : Fin n → ℝ≥0∞)
    (L : Fin n → Ω → Y) (hL : ∀ i, Measurable (L i)) :
    Measurable (fun p : Ω × X => renEmpirical R w L p.1 p.2) := by
  unfold renEmpirical
  exact Finset.measurable_sum _ fun i _ =>
    measurable_const.mul ((renIncidence_measurable hR).comp
      (((hL i).comp measurable_fst).prodMk measurable_snd))

/-- Each coordinate marginal contributes the same expectation; no
distinctness of labels is required. The good sample retains mass in the
original measure rather than replacing it by the normalized restriction. -/
theorem ren_empirical_direction_draw {n : ℕ} (R : Set (Y × X))
    (hR : MeasurableSet R) (α : Measure X) [IsFiniteMeasure α]
    (hα : α univ ≤ 1) (ν : Measure Ω) [IsFiniteMeasure ν]
    (hν : ν univ ≤ 1) (β : Measure Y)
    (w : Fin n → ℝ≥0∞) (hw : ∑ i, w i = 1)
    (L : Fin n → Ω → Y) (hL : ∀ i, Measurable (L i))
    (hmap : ∀ i, ν.map (L i) = β)
    (G : Set Ω) (hG : MeasurableSet G)
    {a c d b : ℝ≥0∞}
    (ha : a ≤ ∫⁻ y, ∫⁻ x, renIncidence R (y,x) ∂α ∂β)
    (hslack : c + ν Gᶜ < a) (hrich : d + b < c) :
    ∃ ω ∈ G, c ≤ (∫⁻ x, renEmpirical R w L ω x ∂α) ∧
      b ≤ α {x | d ≤ renEmpirical R w L ω x} := by
  let F := fun y => ∫⁻ x, renIncidence R (y,x) ∂α
  have hF : Measurable F := (renIncidence_measurable hR).lintegral_prod_right'
  let g := fun ω => ∫⁻ x, renEmpirical R w L ω x ∂α
  have he : ∀ ω, g ω = ∑ i, w i * F (L i ω) := by
    intro ω
    unfold g renEmpirical
    rw [lintegral_finset_sum]
    · apply Finset.sum_congr rfl
      intro i hi
      have hmi : Measurable (fun x : X => renIncidence R (L i ω,x)) :=
        (renIncidence_measurable hR).comp (measurable_const.prodMk measurable_id)
      exact lintegral_const_mul (w i) hmi
    · intro i hi
      exact measurable_const.mul ((renIncidence_measurable hR).comp
        (measurable_const.prodMk measurable_id))
  have hm : (∫⁻ ω, g ω ∂ν) = ∫⁻ y, F y ∂β := by
    simp_rw [he]
    rw [lintegral_finset_sum]
    · calc
        _ = ∑ i, w i * (∫⁻ y, F y ∂β) := by
          apply Finset.sum_congr rfl
          intro i hi
          have hmi : Measurable (fun ω => F (L i ω)) := hF.comp (hL i)
          rw [lintegral_const_mul (w i) hmi]
          congr 1
          exact (lintegral_map hF (hL i)).symm.trans (by rw [hmap i])
        _ = _ := by rw [← Finset.sum_mul, hw, one_mul]
    · exact fun i _ => measurable_const.mul (hF.comp (hL i))
  have hg : ∀ ω, g ω ≤ 1 := by
    intro ω
    calc
      _ ≤ ∫⁻ _ : X, 1 ∂α := lintegral_mono (renEmpirical_le_one R w hw L ω)
      _ ≤ 1 := by simpa using hα
  obtain ⟨ω,hω,hωmass⟩ := ren_draw_exists ν hν G hG g hg
    (by rw [hm]; exact ha) hslack
  refine ⟨ω,hω,hωmass,ren_rich_mass α hα _ ?_ (renEmpirical_le_one R w hw L ω) hωmass hrich⟩
  exact (renEmpirical_measurable R hR w L hL).comp (measurable_const.prodMk measurable_id)


/-- Capture in a selected fibre is the countably additive mass of the
actual incidence set with its original point measure. -/
theorem renIncidence_integral (R : Set (Y × X)) (hR : MeasurableSet R)
    (α : Measure X) (y : Y) :
    (∫⁻ x, renIncidence R (y,x) ∂α) = α ((fun x => (y,x)) ⁻¹' R) := by
  have hm : Measurable (fun x : X => (y,x)) := measurable_const.prodMk measurable_id
  have hs := hR.preimage hm
  have he : (fun x => renIncidence R (y,x)) =
    ((fun x => (y,x)) ⁻¹' R).indicator (fun _ => (1 : ℝ≥0∞)) := by
    classical
    ext x
    simp [renIncidence, Set.indicator_apply]
  rw [he, lintegral_indicator_const hs, one_mul]

theorem ren_selected_capture_mean {n : ℕ} (E : Fin n → Set Y)
    (C : Fin n → Set (Y × X)) (hE : ∀ i, MeasurableSet (E i))
    (hC : ∀ i, MeasurableSet (C i))
    (α : Measure X) (β : Measure Y) [IsProbabilityMeasure β]
    (hβ : ∀ᵐ y ∂β, y ∈ ⋃ i, E i) {a : ℝ≥0∞}
    (hcap : ∀ i y, y ∈ E i → a ≤ α ((fun x => (y,x)) ⁻¹' C i)) :
    a ≤ ∫⁻ y, ∫⁻ x, renIncidence (renSelectedRelation E C) (y,x) ∂α ∂β := by
  calc
    a = ∫⁻ _ : Y, a ∂β := by simp
    _ ≤ _ := by
      apply lintegral_mono_ae
      filter_upwards [hβ] with y hy
      rw [← renFirstCell_cover E] at hy
      obtain ⟨i,hi⟩ := mem_iUnion.mp hy
      rw [renIncidence_integral _ (renSelectedRelation_measurable E C hE hC),
        renSelectedRelation_fibre E C hi]
      exact hcap i y hi.1

/-- Finite uniform weights, including repeated coordinate labels. -/
theorem ren_uniform_weights {n : ℕ} (hn : 0 < n) :
    ∑ _i : Fin n, (n : ℝ≥0∞)⁻¹ = 1 := by
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm]
  exact ENNReal.inv_mul_cancel (by exact_mod_cast hn.ne') (by simp)

def renOccupancy {n : ℕ} (R : Set (Y × X)) (L : Fin n → Ω → Y)
    (ω : Ω) (x : X) : ℕ := by
  classical
  exact (Finset.univ.filter fun i => (L i ω,x) ∈ R).card

theorem ren_empirical_count {n : ℕ} (R : Set (Y × X)) (L : Fin n → Ω → Y)
    (ω : Ω) (x : X) :
    renEmpirical R (fun _ => (n : ℝ≥0∞)⁻¹) L ω x =
      (n : ℝ≥0∞)⁻¹ * (renOccupancy R L ω x : ℝ≥0∞) := by
  classical
  rw [renEmpirical, ← Finset.mul_sum]
  congr 1
  simp [renOccupancy, renIncidence, Set.indicator_apply, Finset.sum_boole]

end
end Falconer
