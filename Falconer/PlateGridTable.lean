import Falconer.RegularActualLeafTrim

import Mathlib.MeasureTheory.Measure.Prod

/-! Coarse preparation uses finite half-open cell tables, not the number
of their occupied rectangles. In each row all opposite cells are grouped
into one measurable section. Refinement preserves the physical relation. -/
open Set MeasureTheory
open scoped ENNReal BigOperators

namespace Falconer
namespace FrostmanCube
noncomputable section
variable {d e : ℕ}

private theorem table_carrier_measurable (C : FrostmanCube d) : MeasurableSet C.carrier := by
  have h : C.carrier = ⋂ i : Fin d, (fun x : Fin d → ℝ => x i) ⁻¹' Ico (C.origin i) (C.origin i + C.side) := by
    ext x
    simp [carrier]
  rw [h]
  exact MeasurableSet.iInter fun i => (measurable_pi_apply i) measurableSet_Ico

abbrev PlateAddr (d : ℕ) := List (Fin d → Bool)

def plateRow (T : Finset (PlateAddr d × PlateAddr e)) (a : PlateAddr d) :
    Finset (PlateAddr e) := (T.filter fun p => p.1 = a).image Prod.snd

theorem mem_plateRow {T : Finset (PlateAddr d × PlateAddr e)}
    {a : PlateAddr d} {b : PlateAddr e} :
    b ∈ plateRow T a ↔ (a,b) ∈ T := by
  constructor
  · intro h
    obtain ⟨⟨x,y⟩,hp,hy⟩ := Finset.mem_image.mp h
    have ha := (Finset.mem_filter.mp hp).2
    simp only at ha hy
    simpa [ha,hy] using (Finset.mem_filter.mp hp).1
  · intro h
    exact Finset.mem_image.mpr ⟨(a,b), Finset.mem_filter.mpr ⟨h,rfl⟩,rfl⟩

def plateRowSet (D : FrostmanCube e) (T : Finset (PlateAddr d × PlateAddr e))
    (a : PlateAddr d) : Set (Fin e → ℝ) :=
  ⋃ b ∈ plateRow T a, (D.descend b).carrier

def plateTableSet (C : FrostmanCube d) (D : FrostmanCube e)
    (T : Finset (PlateAddr d × PlateAddr e)) : Set ((Fin d → ℝ) × (Fin e → ℝ)) :=
  ⋃ p ∈ T, (C.descend p.1).carrier ×ˢ (D.descend p.2).carrier

theorem plateTable_mem (C : FrostmanCube d) (D : FrostmanCube e)
    (T : Finset (PlateAddr d × PlateAddr e)) (x : Fin d → ℝ) (y : Fin e → ℝ) :
    (x,y) ∈ plateTableSet C D T ↔
      ∃ a b, (a,b) ∈ T ∧ x ∈ (C.descend a).carrier ∧ y ∈ (D.descend b).carrier := by
  simp only [plateTableSet,Set.mem_iUnion,Set.mem_prod]
  constructor
  · rintro ⟨⟨a,b⟩,h,ha,hb⟩
    exact ⟨a,b,h,ha,hb⟩
  · rintro ⟨a,b,h,ha,hb⟩
    exact ⟨(a,b),h,ha,hb⟩

theorem plateRowSet_measurable (D : FrostmanCube e)
    (T : Finset (PlateAddr d × PlateAddr e)) (a : PlateAddr d) :
    MeasurableSet (plateRowSet D T a) :=
  (plateRow T a).measurableSet_biUnion fun b _ => table_carrier_measurable (D.descend b)

theorem plateTableSet_measurable (C : FrostmanCube d) (D : FrostmanCube e)
    (T : Finset (PlateAddr d × PlateAddr e)) :
    MeasurableSet (plateTableSet C D T) :=
  T.measurableSet_biUnion fun p _ =>
    (table_carrier_measurable (C.descend p.1)).prod (table_carrier_measurable (D.descend p.2))

theorem plateTable_mono (C : FrostmanCube d) (D : FrostmanCube e)
    {S T : Finset (PlateAddr d × PlateAddr e)} (h : S ⊆ T) :
    plateTableSet C D S ⊆ plateTableSet C D T := by
  rintro ⟨x,y⟩ hx
  obtain ⟨a,b,hab,ha,hb⟩ := (plateTable_mem C D S x y).mp hx
  exact (plateTable_mem C D T x y).mpr ⟨a,b,h hab,ha,hb⟩

theorem plateTable_row_repr (C : FrostmanCube d) (D : FrostmanCube e)
    (T : Finset (PlateAddr d × PlateAddr e)) (A : Finset (PlateAddr d))
    (hA : ∀ p ∈ T, p.1 ∈ A) :
    plateTableSet C D T = ⋃ a ∈ A, (C.descend a).carrier ×ˢ plateRowSet D T a := by
  ext p
  rcases p with ⟨x,y⟩
  rw [plateTable_mem]
  simp only [Set.mem_iUnion,Set.mem_prod,plateRowSet]
  constructor
  · rintro ⟨a,b,hab,ha,hb⟩
    exact ⟨a,hA (a,b) hab,ha,b,mem_plateRow.mpr hab,hb⟩
  · rintro ⟨a,ha,hx,b,hb,hy⟩
    exact ⟨a,b,mem_plateRow.mp hb,hx,hy⟩

def plateDepth (j : ℕ) (T : Finset (PlateAddr d × PlateAddr e)) : Prop :=
  ∀ p ∈ T, p.1.length = j ∧ p.2.length = j

theorem plateTable_row_section (C : FrostmanCube d) (D : FrostmanCube e)
    (T : Finset (PlateAddr d × PlateAddr e)) (j : ℕ) (hT : plateDepth j T)
    (a : PlateAddr d) (ha : a.length = j) (x : Fin d → ℝ)
    (hx : x ∈ (C.descend a).carrier) :
    {y | (x,y) ∈ plateTableSet C D T} = plateRowSet D T a := by
  ext y
  change (x,y) ∈ plateTableSet C D T ↔ _
  rw [plateTable_mem]
  simp only [plateRowSet,Set.mem_iUnion]
  constructor
  · rintro ⟨p,b,hpb,hxp,hy⟩
    have hp := (hT _ hpb).1
    have he : p = a := C.descend_eq_of_mem _ _ (hp.trans ha.symm) hxp hx
    exact ⟨b,mem_plateRow.mpr (he ▸ hpb),hy⟩
  · rintro ⟨b,hb,hy⟩
    exact ⟨a,b,mem_plateRow.mp hb,hx,hy⟩

theorem plateTable_rows_card (T : Finset (PlateAddr d × PlateAddr e))
    (j : ℕ) (hT : plateDepth j T) :
    (T.image Prod.fst).card ≤ 2^(d*j) := by
  have hs : T.image Prod.fst ⊆ frontier j ([] : PlateAddr d) := by
    intro a ha
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp ha
    exact (frontier_spec j).mpr ⟨p.1,(hT p hp).1,by simp⟩
  exact (Finset.card_le_card hs).trans_eq (frontier_card_exact _ _)

/-- Each stage is evaluated by original product measure; the row cost has
only one term per first cell, not one term per selected plate. -/
theorem plateTable_mass (C : FrostmanCube d) (D : FrostmanCube e)
    (T : Finset (PlateAddr d × PlateAddr e)) (j : ℕ) (hT : plateDepth j T)
    (μ : Measure (Fin d → ℝ)) (ν : Measure (Fin e → ℝ)) [SFinite ν] :
    (μ.prod ν) (plateTableSet C D T) =
      ∑ a ∈ T.image Prod.fst, μ (C.descend a).carrier * ν (plateRowSet D T a) := by
  rw [plateTable_row_repr C D T (T.image Prod.fst)
    (fun p hp => Finset.mem_image_of_mem _ hp)]
  have hd : (↑(T.image Prod.fst) : Set (PlateAddr d)).PairwiseDisjoint
      (fun a => (C.descend a).carrier ×ˢ plateRowSet D T a) := by
    intro a ha b hb hab
    change Disjoint ((C.descend a).carrier ×ˢ plateRowSet D T a)
      ((C.descend b).carrier ×ˢ plateRowSet D T b)
    rw [Set.disjoint_left]
    rintro ⟨x,y⟩ hxa hxb
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hb
    exact hab (C.descend_eq_of_mem _ _ ((hT p hp).1.trans (hT q hq).1.symm) hxa.1 hxb.1)
  rw [measure_biUnion_finset hd (fun a _ =>
    (table_carrier_measurable (C.descend a)).prod (plateRowSet_measurable D T a))]
  simp only [Measure.prod_prod]

/-- The refinement enumerates all physically finer descendants of a
surviving coarse pair. No mass is lost at refinement itself. -/
def plateRefine (T : Finset (PlateAddr d × PlateAddr e)) (n : ℕ) :
    Finset (PlateAddr d × PlateAddr e) :=
  T.biUnion fun p => (frontier n p.1).product (frontier n p.2)

theorem plateRefine_depth (T : Finset (PlateAddr d × PlateAddr e)) (j n : ℕ)
    (hT : plateDepth j T) : plateDepth (j+n) (plateRefine T n) := by
  intro p hp
  obtain ⟨q,hq,hpq⟩ := Finset.mem_biUnion.mp hp
  obtain ⟨u,hu,he⟩ := (frontier_spec n).mp (Finset.mem_product.mp hpq).1
  obtain ⟨v,hv,hf⟩ := (frontier_spec n).mp (Finset.mem_product.mp hpq).2
  simp [he,hf,hu,hv,(hT q hq).1,(hT q hq).2]

theorem plateRefine_exact (C : FrostmanCube d) (D : FrostmanCube e)
    (T : Finset (PlateAddr d × PlateAddr e)) (n : ℕ) :
    plateTableSet C D (plateRefine T n) = plateTableSet C D T := by
  ext p
  rcases p with ⟨x,y⟩
  rw [plateTable_mem,plateTable_mem]
  constructor
  · rintro ⟨a,b,hab,hxa,hyb⟩
    obtain ⟨q,hq,h⟩ := Finset.mem_biUnion.mp hab
    obtain ⟨u,hu,he⟩ := (frontier_spec n).mp (Finset.mem_product.mp h).1
    obtain ⟨v,hv,hf⟩ := (frontier_spec n).mp (Finset.mem_product.mp h).2
    change a = _ at he
    change b = _ at hf
    rw [he,descend_append] at hxa
    rw [hf,descend_append] at hyb
    exact ⟨q.1,q.2,hq,(C.descend q.1).descend_subset u hxa,(D.descend q.2).descend_subset v hyb⟩
  · rintro ⟨a,b,hab,hxa,hyb⟩
    obtain ⟨u,hu,hxu⟩ := (C.descend a).exists_descend hxa n
    obtain ⟨v,hv,hyv⟩ := (D.descend b).exists_descend hyb n
    refine ⟨a++u,b++v,Finset.mem_biUnion.mpr ⟨(a,b),hab,
      Finset.mem_product.mpr ⟨(frontier_spec n).mpr ⟨u,hu,rfl⟩,
        (frontier_spec n).mpr ⟨v,hv,rfl⟩⟩⟩,?_ ,?_⟩
    · rwa [descend_append]
    · rwa [descend_append]

/-- Tables at successive actual depths define decreasing measurable
relations whenever each new table is a subset of the previous refinement. -/
theorem plateTable_antitone (C : FrostmanCube d) (D : FrostmanCube e)
    (T : ℕ → Finset (PlateAddr d × PlateAddr e))
    (h : ∀ j, T (j+1) ⊆ plateRefine (T j) 1) :
    Antitone (fun j => plateTableSet C D (T j)) := by
  apply antitone_nat_of_succ_le
  intro j
  rw [← plateRefine_exact C D (T j) 1]
  exact plateTable_mono C D (h j)

/-- At one fixed depth, Boolean differences in the table equal physical
set differences, with no boundary overlap. -/
theorem plateTable_sdiff_exact (C : FrostmanCube d) (D : FrostmanCube e)
    (S T : Finset (PlateAddr d × PlateAddr e)) (j : ℕ)
    (hS : plateDepth j S) (hT : plateDepth j T) :
    plateTableSet C D (S \ T) = plateTableSet C D S \ plateTableSet C D T := by
  classical
  ext p
  rcases p with ⟨x,y⟩
  simp only [Set.mem_diff]
  rw [plateTable_mem,plateTable_mem,plateTable_mem]
  constructor
  · rintro ⟨a,b,hab,hxa,hyb⟩
    have hs := (Finset.mem_sdiff.mp hab).1
    refine ⟨⟨a,b,hs,hxa,hyb⟩,?_⟩
    rintro ⟨c,f,hcf,hxc,hyf⟩
    have hac := C.descend_eq_of_mem _ _ ((hS _ hs).1.trans (hT _ hcf).1.symm) hxa hxc
    have hbf := D.descend_eq_of_mem _ _ ((hS _ hs).2.trans (hT _ hcf).2.symm) hyb hyf
    exact (Finset.mem_sdiff.mp hab).2 (by change a = c at hac; change b = f at hbf; rw [hac,hbf]; exact hcf)
  · rintro ⟨⟨a,b,hab,hxa,hyb⟩,hn⟩
    exact ⟨a,b,Finset.mem_sdiff.mpr ⟨hab,fun ht => hn ⟨a,b,ht,hxa,hyb⟩⟩,hxa,hyb⟩

theorem plateTable_disjoint (C : FrostmanCube d) (D : FrostmanCube e)
    (S T : Finset (PlateAddr d × PlateAddr e)) (j : ℕ)
    (hS : plateDepth j S) (hT : plateDepth j T) (h : Disjoint S T) :
    Disjoint (plateTableSet C D S) (plateTableSet C D T) := by
  rw [Set.disjoint_left]
  rintro ⟨x,y⟩ hx hy
  obtain ⟨a,b,hab,hxa,hyb⟩ := (plateTable_mem C D S x y).mp hx
  obtain ⟨c,f,hcf,hxc,hyf⟩ := (plateTable_mem C D T x y).mp hy
  have hac := C.descend_eq_of_mem _ _ ((hS _ hab).1.trans (hT _ hcf).1.symm) hxa hxc
  have hbf := D.descend_eq_of_mem _ _ ((hS _ hab).2.trans (hT _ hcf).2.symm) hyb hyf
  exact Finset.disjoint_left.mp h hab (by change a = c at hac; change b = f at hbf; rw [hac,hbf]; exact hcf)

/-- Stage labels partition the newly deleted original pairs; the two
orientations are disjoint even if their selected geometric plates cross. -/
theorem plateTable_two_deletions (C : FrostmanCube d) (D : FrostmanCube e)
    (R S T : Finset (PlateAddr d × PlateAddr e)) (j : ℕ)
    (hR : plateDepth j R) (hS : plateDepth j S) (hT : plateDepth j T)
    (hSR : S ⊆ R) (hTS : T ⊆ S) :
    Disjoint (plateTableSet C D (R \ S)) (plateTableSet C D (S \ T)) ∧
      plateTableSet C D (R \ T) =
        plateTableSet C D (R \ S) ∪ plateTableSet C D (S \ T) := by
  rw [plateTable_sdiff_exact C D R S j hR hS,
    plateTable_sdiff_exact C D S T j hS hT,
    plateTable_sdiff_exact C D R T j hR hT]
  have hS' := plateTable_mono C D hSR
  have hT' := plateTable_mono C D hTS
  constructor
  · exact Set.disjoint_left.mpr fun _ hx hy => hx.2 hy.1
  · ext x
    simp only [Set.mem_diff,Set.mem_union]
    constructor
    · rintro ⟨hR,hT⟩
      by_cases hh : x ∈ plateTableSet C D S
      · exact Or.inr ⟨hh,hT⟩
      · exact Or.inl ⟨hR,hh⟩
    · rintro (⟨hR,hS⟩ | ⟨hS,hT⟩)
      · exact ⟨hR,fun hx => hS (hT' hx)⟩
      · exact ⟨hS' hS,hT⟩

end
end FrostmanCube
end Falconer
