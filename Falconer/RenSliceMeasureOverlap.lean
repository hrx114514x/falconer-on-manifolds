import Falconer.RenSliceOverlapSelection
import Mathlib.MeasureTheory.Measure.Real

/-! Actual probability-measure version of the q=2 finite occupied-cell
overlap selection. The parameter space itself need not be finite. -/
open Set Finset MeasureTheory
open scoped ENNReal BigOperators
namespace Falconer
noncomputable section

variable {α Ω : Type*} [DecidableEq α] [MeasurableSpace Ω]

/-- A finite-valued measurable family of dense subsets has a fixed
parameter and a measurable family of large-overlap partners. -/
theorem renOverlap_measure_selected (μ : Measure Ω) [IsProbabilityMeasure μ]
    (U : Finset α) (hU : U.Nonempty) (f : Ω → Finset α)
    (hf : ∀ V : Finset α, MeasurableSet (f ⁻¹' {V}))
    (ρ : ℝ) (hρ : 0 ≤ ρ) (hρ₁ : ρ ≤ 1)
    (hsub : ∀ ω, f ω ⊆ U) (hcard : ∀ ω, ρ*(U.card:ℝ) ≤ (f ω).card) :
    ∃ ω₀ : Ω, let G := {ω | (ρ^2/2)*(U.card:ℝ) ≤ (f ω₀ ∩ f ω).card}
      ω₀ ∈ G ∧ MeasurableSet G ∧ ρ^2/2 ≤ μ.real G := by
  classical
  let T := U.powerset.filter (fun V => ρ*(U.card:ℝ) ≤ V.card)
  let w (V : Finset α) := μ.real (f ⁻¹' {V})
  have hT (ω : Ω) : f ω ∈ T := mem_filter.mpr ⟨mem_powerset.mpr (hsub ω),hcard ω⟩
  have hu : f ⁻¹' (↑T : Set (Finset α)) = univ := by
    ext ω
    simp [hT ω]
  have hsum : ∑ V ∈ T, w V = 1 := by
    unfold w
    rw [sum_measureReal_preimage_singleton T (fun V _ => hf V),hu]
    simp [measureReal_def]
  obtain ⟨V,hV,hVw,hVgood⟩ := renOverlap_weighted_selected U T w ρ hρ hρ₁ hU
    (fun V _ => ENNReal.toReal_nonneg) hsum
    (fun V hV => mem_powerset.mp (mem_filter.mp hV).1)
    (fun V hV => (mem_filter.mp hV).2)
  have hω : ∃ ω₀ : Ω, f ω₀ = V := by
    by_contra! hn
    have he : f ⁻¹' ({V}:Set (Finset α)) = ∅ := by
      ext ω
      simp [hn ω]
    unfold w at hVw
    simp [he] at hVw
  obtain ⟨ω₀,hω₀⟩ := hω
  refine ⟨ω₀,?_⟩
  let G := T.filter (fun W => (ρ^2/2)*(U.card:ℝ) ≤ (V∩W).card)
  have hG : f ⁻¹' (↑G : Set (Finset α)) = {ω | (ρ^2/2)*(U.card:ℝ) ≤ (f ω₀∩f ω).card} := by
    ext ω
    change f ω ∈ G ↔ _
    rw [hω₀]
    simp [G,hT ω]
  have hm : MeasurableSet (f ⁻¹' (↑G : Set (Finset α))) := by
    have he : f ⁻¹' (↑G : Set (Finset α)) = ⋃ W∈G, f ⁻¹' {W} := by
      ext ω
      simp only [Set.mem_preimage,mem_coe,mem_iUnion,mem_singleton_iff]
      constructor
      · intro h
        exact ⟨_,h,rfl⟩
      · rintro ⟨_,h,rfl⟩
        exact h
    rw [he]
    exact Finset.measurableSet_biUnion _ (fun W _ => hf W)
  have hm' : ρ^2/2 ≤ μ.real (f ⁻¹' (↑G : Set (Finset α))) := by
    rw [← sum_measureReal_preimage_singleton G (fun W _ => hf W)]
    exact hVgood
  have hρ₂ : ρ^2/2 ≤ ρ := by
    nlinarith [mul_nonneg hρ (sub_nonneg.mpr hρ₁)]
  refine ⟨?_,hG ▸ hm,hG ▸ hm'⟩
  change (ρ^2/2)*(U.card:ℝ) ≤ (f ω₀∩f ω₀).card
  simp only [Finset.inter_self]
  exact (mul_le_mul_of_nonneg_right hρ₂ (by positivity)).trans (hcard ω₀)


/-- Measurable product label fibres, built as an explicit finite union
of intersections, without any unproved measurable BSG selection. -/
theorem renOverlap_product_fibres {β : Type*} [DecidableEq β]
    (P : Finset α) (Q : Finset β) (f : Ω → Finset α) (g : Ω → Finset β)
    (hf : ∀ V : Finset α, MeasurableSet (f ⁻¹' {V}))
    (hg : ∀ W : Finset β, MeasurableSet (g ⁻¹' {W}))
    (hsubF : ∀ ω, f ω ⊆ P) (hsubG : ∀ ω, g ω ⊆ Q) (V : Finset (α × β)) :
    MeasurableSet ((fun ω => (f ω).product (g ω)) ⁻¹' {V}) := by
  classical
  have he : ((fun ω => (f ω).product (g ω)) ⁻¹' ({V}:Set (Finset (α×β)))) =
      ⋃ p ∈ P.powerset, ⋃ q ∈ Q.powerset.filter (fun q => p.product q = V),
        (f ⁻¹' {p}) ∩ (g ⁻¹' {q}) := by
    ext ω
    simp only [Set.mem_preimage,Set.mem_singleton_iff,Set.mem_iUnion,Finset.mem_filter,
      Finset.mem_powerset,Set.mem_inter_iff]
    constructor
    · intro h
      exact ⟨f ω,hsubF ω,g ω,⟨hsubG ω,h⟩,rfl,rfl⟩
    · rintro ⟨p,hp,q,⟨hq,h⟩,rfl,rfl⟩
      exact h
  rw [he]
  apply Finset.measurableSet_biUnion
  intro p hp
  apply Finset.measurableSet_biUnion
  intro q hq
  exact (hf p).inter (hg q)

private theorem renOverlap_inter_product {β : Type*} [DecidableEq β]
    (P P' : Finset α) (Q Q' : Finset β) :
    P.product Q ∩ P'.product Q' = (P∩P').product (Q∩Q') := by
  ext p
  constructor
  · intro h
    obtain ⟨hp,hp'⟩ := Finset.mem_inter.mp h
    obtain ⟨hP,hQ⟩ := Finset.mem_product.mp hp
    obtain ⟨hP',hQ'⟩ := Finset.mem_product.mp hp'
    exact Finset.mem_product.mpr ⟨Finset.mem_inter.mpr ⟨hP,hP'⟩,Finset.mem_inter.mpr ⟨hQ,hQ'⟩⟩
  · intro h
    obtain ⟨hp,hq⟩ := Finset.mem_product.mp h
    obtain ⟨hP,hP'⟩ := Finset.mem_inter.mp hp
    obtain ⟨hQ,hQ'⟩ := Finset.mem_inter.mp hq
    exact Finset.mem_inter.mpr ⟨Finset.mem_product.mpr ⟨hP,hQ⟩,Finset.mem_product.mpr ⟨hP',hQ'⟩⟩

/-- For actual dense product labels, one common reference gives
large overlaps on both sides simultaneously, on a measurable set of
parameters with a quantitative positive probability lower bound. -/
theorem renOverlap_product_selected {β : Type*} [DecidableEq β]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (P : Finset α) (Q : Finset β) (hP : P.Nonempty) (hQ : Q.Nonempty)
    (f : Ω → Finset α) (g : Ω → Finset β)
    (hf : ∀ V : Finset α, MeasurableSet (f ⁻¹' {V}))
    (hg : ∀ W : Finset β, MeasurableSet (g ⁻¹' {W}))
    (u v : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v) (hu₁ : u ≤ 1) (hv₁ : v ≤ 1)
    (hsubF : ∀ ω, f ω ⊆ P) (hsubG : ∀ ω, g ω ⊆ Q)
    (hdF : ∀ ω, u*(P.card:ℝ) ≤ (f ω).card)
    (hdG : ∀ ω, v*(Q.card:ℝ) ≤ (g ω).card) :
    ∃ ω₀ : Ω, ∃ G : Set Ω, ω₀ ∈ G ∧ MeasurableSet G ∧ (u*v)^2/2 ≤ μ.real G ∧
      ∀ ω∈G, ((u*v)^2/2)*(P.card:ℝ) ≤ (f ω₀∩f ω).card ∧
        ((u*v)^2/2)*(Q.card:ℝ) ≤ (g ω₀∩g ω).card := by
  classical
  have hPQ : (P.product Q).Nonempty := by
    obtain ⟨p,hp⟩ := hP
    obtain ⟨q,hq⟩ := hQ
    exact ⟨(p,q),mem_product.mpr ⟨hp,hq⟩⟩
  let F := fun ω => (f ω).product (g ω)
  have hsub (ω : Ω) : F ω ⊆ P.product Q := by
    intro p hp
    obtain ⟨hp₁,hp₂⟩ := mem_product.mp hp
    exact mem_product.mpr ⟨hsubF ω hp₁,hsubG ω hp₂⟩
  have hd (ω : Ω) : u*v*((P.product Q).card:ℝ) ≤ (F ω).card := by
    change u*v*((P.product Q).card:ℝ) ≤ ((f ω).product (g ω)).card
    rw [show (P.product Q).card = P.card*Q.card from Finset.card_product _ _,
      show ((f ω).product (g ω)).card = (f ω).card*(g ω).card from Finset.card_product _ _,
      Nat.cast_mul,Nat.cast_mul]
    calc
      _ = (u*P.card)*(v*Q.card) := by ring
      _ ≤ _ := mul_le_mul (hdF ω) (hdG ω) (by positivity) (by positivity)
  obtain ⟨ω₀,hω₀⟩ := renOverlap_measure_selected μ (P.product Q) hPQ F
    (renOverlap_product_fibres P Q f g hf hg hsubF hsubG) (u*v) (mul_nonneg hu hv)
    (by nlinarith [mul_le_mul hu₁ hv₁ hv (by norm_num)]) hsub hd
  let G := {ω | ((u*v)^2/2)*((P.product Q).card:ℝ) ≤ (F ω₀ ∩ F ω).card}
  refine ⟨ω₀,G,hω₀.1,hω₀.2.1,hω₀.2.2,?_⟩
  intro ω hω
  change ((u*v)^2/2)*((P.product Q).card:ℝ) ≤ (F ω₀ ∩ F ω).card at hω
  change ((u*v)^2/2)*((P.product Q).card:ℝ) ≤
    (((f ω₀).product (g ω₀)) ∩ ((f ω).product (g ω))).card at hω
  rw [renOverlap_inter_product,
    show (P.product Q).card = P.card*Q.card from Finset.card_product _ _,
    show ((f ω₀∩f ω).product (g ω₀∩g ω)).card =
       (f ω₀∩f ω).card*(g ω₀∩g ω).card from Finset.card_product _ _,
    Nat.cast_mul,Nat.cast_mul] at hω
  have hp : ((f ω₀∩f ω).card:ℝ) ≤ P.card := by
    exact_mod_cast card_le_card ((inter_subset_left : f ω₀∩f ω ⊆ f ω₀).trans (hsubF ω₀))
  have hq : ((g ω₀∩g ω).card:ℝ) ≤ Q.card := by
    exact_mod_cast card_le_card ((inter_subset_left : g ω₀∩g ω ⊆ g ω₀).trans (hsubG ω₀))
  have hpp : 0 < (P.card:ℝ) := by exact_mod_cast card_pos.mpr hP
  have hqq : 0 < (Q.card:ℝ) := by exact_mod_cast card_pos.mpr hQ
  constructor
  · apply (mul_le_mul_right hqq).mp
    calc
      _ = ((u*v)^2/2)*((P.card:ℝ)*Q.card) := by ring
      _ ≤ _ := hω.trans (mul_le_mul_of_nonneg_left hq (by positivity))
  · apply (mul_le_mul_left hpp).mp
    have hh := hω.trans (mul_le_mul_of_nonneg_right hp (by positivity))
    convert hh using 1 <;> ring

end
end Falconer
