import Falconer.RenBushActualFreeze

/-! Relabel an original finite incidence graph by an injective physical
point embedding. No incidence changes under the relabeling, including
both deterministic cuts and the actual far-neighbor unions. -/
open Finset Set
open scoped BigOperators
namespace Falconer
noncomputable section

variable {α β W : Type*} [DecidableEq α] [DecidableEq β] [DecidableEq W]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
variable (f : α ↪ W) (P : Finset α) (T : Finset β)
    (R : α → β → Prop) (R' : W → β → Prop) [DecidableRel R] [DecidableRel R']

theorem renBushRelabel_row (h : ∀ p t, R' (f p) t ↔ R p t) (p : α) :
    T.filter (R' (f p)) = T.filter (R p) := by
  ext t
  simp [h]

theorem renBushRelabel_col (h : ∀ p t, R' (f p) t ↔ R p t)
    (S : Finset α) (t : β) :
    (S.map f).filter (fun p => R' p t) = (S.filter (fun p => R p t)).map f := by
  rw [Finset.filter_map]
  congr 1
  ext p
  simp [Function.comp_def,h]

theorem renBushRelabel_inc (h : ∀ p t, R' (f p) t ↔ R p t) :
    renBushInc (P.map f) T R' = renBushInc P T R := by
  rw [renBushInc_rows,renBushInc_rows,Finset.sum_map]
  apply Finset.sum_congr rfl
  intro p hp
  rw [renBushRelabel_row f T R R' h p]

theorem renBushRelabel_Pcut (h : ∀ p t, R' (f p) t ↔ R p t) :
    renBushPcut (P.map f) T R' = (renBushPcut P T R).map f := by
  unfold renBushPcut
  rw [renBushRelabel_inc f P T R R' h,Finset.card_map,Finset.filter_map]
  congr 1
  ext p
  simp only [Finset.mem_filter,Function.comp_apply,renBushRelabel_row f T R R' h p]

theorem renBushRelabel_Tcut (h : ∀ p t, R' (f p) t ↔ R p t) :
    renBushTcut (P.map f) T R' = renBushTcut P T R := by
  unfold renBushTcut
  rw [renBushRelabel_inc f P T R R' h,renBushRelabel_Pcut f P T R R' h]
  ext t
  simp only [Finset.mem_filter,renBushRelabel_col f R R' h,Finset.card_map]

theorem renBushRelabel_centers (h : ∀ p t, R' (f p) t ↔ R p t) :
    renBushCenters (P.map f) T R' = (renBushCenters P T R).map f := by
  unfold renBushCenters
  rw [renBushRelabel_inc f P T R R' h,Finset.card_map,renBushRelabel_Pcut f P T R R' h,
    renBushRelabel_Tcut f P T R R' h,Finset.filter_map]
  congr 1
  ext p
  simp only [Finset.mem_filter,Function.comp_apply,renBushRelabel_row f (renBushTcut P T R) R R' h p]

/-- Relabel the exact actual far union using the same relation and far
predicate. The image contains no extra points and no witnesses are
discarded. -/
theorem renBushRelabel_farUnion (h : ∀ p t, R' (f p) t ↔ R p t)
    (Far : α → α → Prop) [DecidableRel Far] (Far' : W → W → Prop) [DecidableRel Far']
    (hFar : ∀ p q, Far' (f p) (f q) ↔ Far p q) (p : α) :
    renBushActualNeighbors (P.map f) T R' Far' (f p) =
      (renBushFarUnion (renBushPcut P T R) ((renBushTcut P T R).filter (R p)) R (Far p)).map f := by
  ext w
  constructor
  · intro hw
    obtain ⟨hw',hf,t,ht,hRp,hRw⟩ := (renBushActualNeighbors_mem _ _ _ _ _ _).mp hw
    rw [renBushRelabel_Pcut f P T R R' h] at hw'
    obtain ⟨q,hq,rfl⟩ := Finset.mem_map.mp hw'
    rw [renBushRelabel_Tcut f P T R R' h] at ht
    apply Finset.mem_map.mpr
    refine ⟨q,?_,rfl⟩
    exact (renBushFarUnion_mem _ _ _ _ _).mpr ⟨hq,(hFar p q).mp hf,
      t,Finset.mem_filter.mpr ⟨ht,(h p t).mp hRp⟩,(h q t).mp hRw⟩
  · intro hw
    obtain ⟨q,hq,rfl⟩ := Finset.mem_map.mp hw
    obtain ⟨hqS,hfq,t,ht,hqR⟩ := (renBushFarUnion_mem _ _ _ _ _).mp hq
    obtain ⟨htT,hpR⟩ := Finset.mem_filter.mp ht
    apply (renBushActualNeighbors_mem _ _ _ _ _ _).mpr
    refine ⟨?_,(hFar p q).mpr hfq,t,?_,(h p t).mpr hpR,(h q t).mpr hqR⟩
    · rw [renBushRelabel_Pcut f P T R R' h]
      exact Finset.mem_map.mpr ⟨q,hqS,rfl⟩
    · rwa [renBushRelabel_Tcut f P T R R' h]

end
end Falconer
