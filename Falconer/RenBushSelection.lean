import Falconer.RenBSGWalks
import Mathlib.Tactic

/-! The deterministic incidence-graph selection in Ren §3.2.
A single relation R is used throughout, and all bush neighbors live in
the original high-degree cut P′ rather than the larger P. -/
open Finset
namespace Falconer
noncomputable section
open scoped BigOperators
variable {X Y : Type*} [DecidableEq X] [DecidableEq Y]
variable (P : Finset X) (T : Finset Y) (R : X → Y → Prop) [DecidableRel R]

def renBushInc : ℝ := (bsgEdges P T R).card

def renBushPcut : Finset X := P.filter fun p =>
  renBushInc P T R/(4*(P.card:ℝ)) ≤ ((T.filter (R p)).card:ℝ)

def renBushTcut : Finset Y := T.filter fun t =>
  renBushInc P T R/(4*(T.card:ℝ)) ≤ (((renBushPcut P T R).filter fun p => R p t).card:ℝ)

def renBushCenters : Finset X := (renBushPcut P T R).filter fun p =>
  renBushInc P T R/(4*(P.card:ℝ)) ≤ (((renBushTcut P T R).filter (R p)).card:ℝ)

theorem renBushInc_rows : renBushInc P T R = ∑ p ∈ P, ((T.filter (R p)).card:ℝ) := by
  unfold renBushInc
  rw [bsgEdges_card_rows,Nat.cast_sum]

theorem renBushInc_cols : renBushInc P T R = ∑ t ∈ T, ((P.filter fun p => R p t).card:ℝ) := by
  unfold renBushInc
  rw [bsgEdges_card_cols,Nat.cast_sum]

theorem renBushInc_nonneg : 0 ≤ renBushInc P T R := by unfold renBushInc; positivity

private theorem renBush_prune_sum {A : Type*} [DecidableEq A] (S : Finset A)
    (f : A → ℝ) (θ : ℝ) (hθ : 0 ≤ θ) :
    (∑ x ∈ S, f x) ≤ (∑ x ∈ S.filter (fun x => θ ≤ f x), f x) + S.card*θ := by
  classical
  let G := S.filter (fun x => θ ≤ f x)
  have hG : G ⊆ S := filter_subset _ _
  change (∑ x ∈ S, f x) ≤ (∑ x ∈ G, f x) + S.card*θ
  rw [← Finset.sum_sdiff hG]
  have hrem : (∑ x ∈ S\G, f x) ≤ S.card*θ := by
    calc
      _ ≤ ∑ _x ∈ S\G, θ := by
        apply sum_le_sum
        intro x hx
        obtain ⟨hxS,hxG⟩ := mem_sdiff.mp hx
        exact le_of_lt (lt_of_not_ge (fun h => hxG (mem_filter.mpr ⟨hxS,h⟩)))
      _ = ((S\G).card:ℝ)*θ := by simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast card_le_card (sdiff_subset : S\G ⊆ S)) hθ
  linarith

theorem renBushPcut_subset : renBushPcut P T R ⊆ P := filter_subset _ _

theorem renBushTcut_subset : renBushTcut P T R ⊆ T := filter_subset _ _

theorem renBushCenters_subset : renBushCenters P T R ⊆ renBushPcut P T R :=
  filter_subset _ _

theorem renBushPcut_degree {p : X} (hp : p ∈ renBushPcut P T R) :
    renBushInc P T R/(4*(P.card:ℝ)) ≤ ((T.filter (R p)).card:ℝ) :=
  (mem_filter.mp hp).2

theorem renBushTcut_degree {t : Y} (ht : t ∈ renBushTcut P T R) :
    renBushInc P T R/(4*(T.card:ℝ)) ≤
      (((renBushPcut P T R).filter fun p => R p t).card:ℝ) := (mem_filter.mp ht).2

theorem renBushCenters_degree {p : X} (hp : p ∈ renBushCenters P T R) :
    renBushInc P T R/(4*(P.card:ℝ)) ≤
      (((renBushTcut P T R).filter (R p)).card:ℝ) := (mem_filter.mp hp).2

theorem renBushPcut_retention (hP : P.Nonempty) :
    3*renBushInc P T R/4 ≤ renBushInc (renBushPcut P T R) T R := by
  classical
  let I := renBushInc P T R
  have hI : 0 ≤ I := renBushInc_nonneg P T R
  have hp : 0 < (P.card:ℝ) := by exact_mod_cast card_pos.mpr hP
  rw [renBushInc_rows (renBushPcut P T R) T R]
  have h := renBush_prune_sum P (fun p => ((T.filter (R p)).card:ℝ))
    (I/(4*(P.card:ℝ))) (by positivity)
  rw [← renBushInc_rows] at h
  change I ≤ (∑ p ∈ renBushPcut P T R, ((T.filter (R p)).card:ℝ))+
      P.card*(I/(4*(P.card:ℝ))) at h
  have he : (P.card:ℝ)*(I/(4*(P.card:ℝ))) = I/4 := by field_simp [hp.ne']; ring
  rw [he] at h
  change 3*I/4 ≤ _
  linarith

theorem renBushTcut_retention (hP : P.Nonempty) (hT : T.Nonempty) :
    renBushInc P T R/2 ≤ renBushInc (renBushPcut P T R) (renBushTcut P T R) R := by
  classical
  let I := renBushInc P T R
  have hI : 0 ≤ I := renBushInc_nonneg P T R
  have ht : 0 < (T.card:ℝ) := by exact_mod_cast card_pos.mpr hT
  have hprev := renBushPcut_retention P T R hP
  rw [renBushInc_cols (renBushPcut P T R) (renBushTcut P T R) R]
  have h := renBush_prune_sum T (fun t => (((renBushPcut P T R).filter fun p => R p t).card:ℝ))
    (I/(4*(T.card:ℝ))) (by positivity)
  rw [← renBushInc_cols] at h
  change renBushInc (renBushPcut P T R) T R ≤
    (∑ t ∈ renBushTcut P T R, (((renBushPcut P T R).filter fun p => R p t).card:ℝ))+
      T.card*(I/(4*(T.card:ℝ))) at h
  have he : (T.card:ℝ)*(I/(4*(T.card:ℝ))) = I/4 := by field_simp [ht.ne']; ring
  rw [he] at h
  change I/2 ≤ _
  linarith

theorem renBushCenters_retention (hP : P.Nonempty) (hT : T.Nonempty) :
    renBushInc P T R/4 ≤ renBushInc (renBushCenters P T R) (renBushTcut P T R) R := by
  classical
  let I := renBushInc P T R
  have hI : 0 ≤ I := renBushInc_nonneg P T R
  have hp : 0 < (P.card:ℝ) := by exact_mod_cast card_pos.mpr hP
  have hprev := renBushTcut_retention P T R hP hT
  rw [renBushInc_rows (renBushCenters P T R) (renBushTcut P T R) R]
  have h := renBush_prune_sum (renBushPcut P T R)
    (fun p => (((renBushTcut P T R).filter (R p)).card:ℝ))
    (I/(4*(P.card:ℝ))) (by positivity)
  rw [← renBushInc_rows] at h
  change renBushInc (renBushPcut P T R) (renBushTcut P T R) R ≤
    (∑ p ∈ renBushCenters P T R, (((renBushTcut P T R).filter (R p)).card:ℝ))+
      (renBushPcut P T R).card*(I/(4*(P.card:ℝ))) at h
  have hc : ((renBushPcut P T R).card:ℝ) ≤ P.card := by
    exact_mod_cast card_le_card (renBushPcut_subset P T R)
  have he : ((renBushPcut P T R).card:ℝ)*(I/(4*(P.card:ℝ))) ≤ I/4 := by
    calc
      _ ≤ (P.card:ℝ)*(I/(4*(P.card:ℝ))) := mul_le_mul_of_nonneg_right hc (by positivity)
      _ = _ := by field_simp [hp.ne']; ring
  change I/4 ≤ _
  linarith

theorem renBushPcut_card_lower (hP : P.Nonempty) {M : ℝ} (hM : 0 < M)
    (hdeg : ∀ p ∈ P, ((T.filter (R p)).card:ℝ) ≤ M) :
    3*renBushInc P T R/(4*M) ≤ (renBushPcut P T R).card := by
  have h := renBushPcut_retention P T R hP
  rw [renBushInc_rows (renBushPcut P T R) T R] at h
  have hh : (∑ p ∈ renBushPcut P T R, ((T.filter (R p)).card:ℝ)) ≤
      ((renBushPcut P T R).card:ℝ)*M := by
    calc
      _ ≤ ∑ _p ∈ renBushPcut P T R, M :=
        sum_le_sum fun p hp => hdeg p (renBushPcut_subset P T R hp)
      _ = _ := by simp
  apply (div_le_iff₀ (by positivity : 0 < 4*M)).mpr
  nlinarith [h.trans hh]

theorem renBushCenters_card_lower (hP : P.Nonempty) (hT : T.Nonempty)
    {M : ℝ} (hM : 0 < M) (hdeg : ∀ p ∈ P, ((T.filter (R p)).card:ℝ) ≤ M) :
    renBushInc P T R/(4*M) ≤ (renBushCenters P T R).card := by
  have h := renBushCenters_retention P T R hP hT
  rw [renBushInc_rows (renBushCenters P T R) (renBushTcut P T R) R] at h
  have hdeg' (p : X) (hp : p ∈ renBushCenters P T R) :
      (((renBushTcut P T R).filter (R p)).card:ℝ) ≤ M := by
    have hc : (((renBushTcut P T R).filter (R p)).card:ℝ) ≤ (T.filter (R p)).card := by
      exact_mod_cast card_le_card (filter_subset_filter _ (renBushTcut_subset P T R))
    exact hc.trans (hdeg p (renBushPcut_subset P T R (renBushCenters_subset P T R hp)))
  have hh : (∑ p ∈ renBushCenters P T R, (((renBushTcut P T R).filter (R p)).card:ℝ)) ≤
      ((renBushCenters P T R).card:ℝ)*M := by
    calc
      _ ≤ ∑ _p ∈ renBushCenters P T R, M := sum_le_sum hdeg'
      _ = _ := by simp
  apply (div_le_iff₀ (by positivity : 0 < 4*M)).mpr
  nlinarith [h.trans hh]

end
end Falconer


/-! Exact finite far-neighbor unions. A pair-multiplicity bound is kept
explicit: it must be proved from the geometric tube parameter net. -/
open Finset
namespace Falconer
noncomputable section
open scoped BigOperators
variable {X Y : Type*} [DecidableEq X] [DecidableEq Y]

def renBushFarUnion (S : Finset X) (B : Finset Y) (R : X → Y → Prop)
    [DecidableRel R] (Far : X → Prop) [DecidablePred Far] : Finset X :=
  B.biUnion (fun t => S.filter fun q => R q t ∧ Far q)

theorem renBushFarUnion_mem (S : Finset X) (B : Finset Y) (R : X → Y → Prop)
    [DecidableRel R] (Far : X → Prop) [DecidablePred Far] (q : X) :
    q ∈ renBushFarUnion S B R Far ↔ q ∈ S ∧ Far q ∧ ∃ t∈B, R q t := by
  constructor
  · intro h
    obtain ⟨t,ht,hq⟩ := mem_biUnion.mp h
    obtain ⟨hqS,hRq,hFar⟩ := mem_filter.mp hq
    exact ⟨hqS,hFar,t,ht,hRq⟩
  · rintro ⟨hq,hFar,t,ht,hRt⟩
    exact mem_biUnion.mpr ⟨t,ht,mem_filter.mpr ⟨hq,hRt,hFar⟩⟩

theorem renBushFarUnion_subset (S : Finset X) (B : Finset Y) (R : X → Y → Prop)
    [DecidableRel R] (Far : X → Prop) [DecidablePred Far] :
    renBushFarUnion S B R Far ⊆ S := by
  intro q hq
  exact (renBushFarUnion_mem S B R Far q |>.mp hq).1

/-- Double counting of the identical far incidences on both sides. -/
theorem renBushFarUnion_count (S : Finset X) (B : Finset Y) (R : X → Y → Prop)
    [DecidableRel R] (Far : X → Prop) [DecidablePred Far] :
    (∑ t ∈ B, ((S.filter fun q => R q t ∧ Far q).card:ℝ)) =
      ∑ q ∈ renBushFarUnion S B R Far, ((B.filter (R q)).card:ℝ) := by
  classical
  let U := renBushFarUnion S B R Far
  let R' := fun q t => R q t ∧ Far q
  have hs : (∑ t ∈ B, ((S.filter fun q => R q t ∧ Far q).card:ℝ)) =
      ∑ q ∈ S, ((B.filter (R' q)).card:ℝ) := by
    exact (renBushInc_cols S B R').symm.trans (renBushInc_rows S B R')
  rw [hs]
  have hsub : U ⊆ S := renBushFarUnion_subset S B R Far
  have hzero (q : X) (hqS : q ∈ S) (hqU : q ∉ U) : (B.filter (R' q)).card = 0 := by
    rw [card_eq_zero]
    apply Finset.eq_empty_iff_forall_not_mem.mpr
    intro t ht
    obtain ⟨htB,hRq,hFar⟩ := mem_filter.mp ht
    exact hqU ((renBushFarUnion_mem S B R Far q).mpr ⟨hqS,hFar,t,htB,hRq⟩)
  have hsum : (∑ q ∈ U, ((B.filter (R' q)).card:ℝ)) =
      ∑ q ∈ S, ((B.filter (R' q)).card:ℝ) := by
    apply sum_subset hsub
    intro q hqS hqU
    simp [hzero q hqS hqU]
  rw [← hsum]
  apply sum_congr rfl
  intro q hq
  have hFar := ((renBushFarUnion_mem S B R Far q).mp hq).2.1
  simp [R',hFar]

/-- Pair-multiplicity charging: each tube contributes at least L far
original points, and each far point is counted in at most C tubes. -/
theorem renBushFarUnion_lower (S : Finset X) (B : Finset Y) (R : X → Y → Prop)
    [DecidableRel R] (Far : X → Prop) [DecidablePred Far] (L C : ℝ)
    (hL : ∀ t∈B, L ≤ ((S.filter fun q => R q t ∧ Far q).card:ℝ))
    (hC : ∀ q∈renBushFarUnion S B R Far, ((B.filter (R q)).card:ℝ) ≤ C) :
    L*B.card ≤ C*(renBushFarUnion S B R Far).card := by
  calc
    L*B.card = ∑ _t ∈ B, L := by simp [mul_comm]
    _ ≤ ∑ t ∈ B, ((S.filter fun q => R q t ∧ Far q).card:ℝ) := sum_le_sum hL
    _ = _ := renBushFarUnion_count S B R Far
    _ ≤ ∑ _q ∈ renBushFarUnion S B R Far, C := sum_le_sum hC
    _ = _ := by simp [mul_comm]

/-- Uniform far-neighbor availability per original incident tube and
pair-incidence multiplicity imply the maximum original row degree. -/
theorem renBush_maxdegree_from_pairs (P : Finset X) (T : Finset Y) (R : X → Y → Prop)
    [DecidableRel R] (Far : X → X → Prop) [DecidableRel Far] {L C : ℝ}
    (hL0 : 0 < L) (hC0 : 0 ≤ C)
    (hfar : ∀ p∈P, ∀ t∈T, R p t →
      L ≤ ((P.filter fun q => R q t ∧ Far p q).card:ℝ))
    (hpair : ∀ p∈P, ∀ q∈P, Far p q →
      ((T.filter fun t => R p t ∧ R q t).card:ℝ) ≤ C) :
    ∀ p∈P, ((T.filter (R p)).card:ℝ) ≤ C*P.card/L := by
  intro p hp
  let B := T.filter (R p)
  let U := renBushFarUnion P B R (Far p)
  have hfar' (t : Y) (ht : t∈B) : L ≤ ((P.filter fun q => R q t ∧ Far p q).card:ℝ) := by
    obtain ⟨htT,hRt⟩ := mem_filter.mp ht
    exact hfar p hp t htT hRt
  have hpair' (q : X) (hq : q∈U) : ((B.filter (R q)).card:ℝ) ≤ C := by
    obtain ⟨hqP,hFar,_⟩ := (renBushFarUnion_mem P B R (Far p) q).mp hq
    have he : B.filter (R q) = T.filter (fun t => R p t ∧ R q t) := by
      ext t
      simp only [B,mem_filter]
      tauto
    rw [he]
    exact hpair p hp q hqP hFar
  have h := renBushFarUnion_lower P B R (Far p) L C hfar' hpair'
  have hU : (U.card:ℝ) ≤ P.card := by
    exact_mod_cast card_le_card (renBushFarUnion_subset P B R (Far p))
  apply (le_div_iff₀ hL0).mpr
  rw [mul_comm]
  exact h.trans (mul_le_mul_of_nonneg_left hU hC0)

private theorem renBush_far_near_card (S : Finset X) (N Far : X → Prop)
    [DecidablePred N] [DecidablePred Far] :
    (S.filter N).card =
      (S.filter fun q => N q ∧ Far q).card + (S.filter fun q => N q ∧ ¬Far q).card := by
  let A := S.filter fun q => N q ∧ Far q
  let B := S.filter fun q => N q ∧ ¬Far q
  have hd : Disjoint A B := by
    apply Finset.disjoint_left.mpr
    intro q hA hB
    exact (mem_filter.mp hB).2.2 (mem_filter.mp hA).2.2
  have he : A∪B = S.filter N := by
    ext q
    simp only [A,B,mem_union,mem_filter]
    tauto
  rw [← he,card_union_of_disjoint hd]

/-- The bush lives in the high-degree cut P′. Subtracting the near
neighbors from the actual P′-degree of every retained tube leaves
enough far neighbors per tube; charging pairs gives the genuine union
lower bound with no appeal to unselected P points. -/
theorem renBush_retained_far_lower (P : Finset X) (T : Finset Y) (R : X → Y → Prop)
    [DecidableRel R] (Far : X → X → Prop) [DecidableRel Far]
    (hP : P.Nonempty) (hT : T.Nonempty) {C : ℝ} (hC : 0 < C)
    (hnear : ∀ p∈renBushCenters P T R, ∀ t∈renBushTcut P T R, R p t →
      (((renBushPcut P T R).filter fun q => R q t ∧ ¬Far p q).card:ℝ) ≤
        renBushInc P T R/(8*(T.card:ℝ)))
    (hpair : ∀ p∈P, ∀ q∈P, Far p q →
      ((T.filter fun t => R p t ∧ R q t).card:ℝ) ≤ C) :
    ∀ p∈renBushCenters P T R,
      renBushInc P T R^2/(32*(P.card:ℝ)*T.card*C) ≤
      (renBushFarUnion (renBushPcut P T R)
        ((renBushTcut P T R).filter (R p)) R (Far p)).card := by
  intro p hp
  let I := renBushInc P T R
  let S := renBushPcut P T R
  let B := (renBushTcut P T R).filter (R p)
  let U := renBushFarUnion S B R (Far p)
  have hI : 0 ≤ I := renBushInc_nonneg P T R
  have hp0 : 0 < (P.card:ℝ) := by exact_mod_cast card_pos.mpr hP
  have ht0 : 0 < (T.card:ℝ) := by exact_mod_cast card_pos.mpr hT
  have hpP : p ∈ P := renBushPcut_subset P T R (renBushCenters_subset P T R hp)
  have hL (t : Y) (ht : t∈B) :
      I/(8*(T.card:ℝ)) ≤ ((S.filter fun q => R q t ∧ Far p q).card:ℝ) := by
    obtain ⟨htT,hRt⟩ := mem_filter.mp ht
    have hprev := renBushTcut_degree P T R htT
    have hnear' := hnear p hp t htT hRt
    have he : ((S.filter fun q => R q t).card:ℝ) =
        ((S.filter fun q => R q t ∧ Far p q).card:ℝ)+
          ((S.filter fun q => R q t ∧ ¬Far p q).card:ℝ) := by
      exact_mod_cast renBush_far_near_card S (fun q => R q t) (Far p)
    change I/(4*(T.card:ℝ)) ≤ ((S.filter fun q => R q t).card:ℝ) at hprev
    change ((S.filter fun q => R q t ∧ ¬Far p q).card:ℝ) ≤ I/(8*(T.card:ℝ)) at hnear'
    have hh : I/(4*(T.card:ℝ)) = 2*(I/(8*(T.card:ℝ))) := by field_simp [ht0.ne']; ring
    rw [hh,he] at hprev
    linarith
  have hpair' (q : X) (hq : q∈U) : ((B.filter (R q)).card:ℝ) ≤ C := by
    obtain ⟨hqS,hFar,_⟩ := (renBushFarUnion_mem S B R (Far p) q).mp hq
    have hqP := renBushPcut_subset P T R hqS
    have hs : B.filter (R q) ⊆ T.filter (fun t => R p t ∧ R q t) := by
      intro t ht
      obtain ⟨htB,hRtq⟩ := mem_filter.mp ht
      obtain ⟨htT,hRtp⟩ := mem_filter.mp htB
      exact mem_filter.mpr ⟨renBushTcut_subset P T R htT,hRtp,hRtq⟩
    exact (show ((B.filter (R q)).card:ℝ) ≤ (T.filter fun t => R p t ∧ R q t).card
      by exact_mod_cast card_le_card hs).trans (hpair p hpP q hqP hFar)
  have hcount := renBushFarUnion_lower S B R (Far p) (I/(8*(T.card:ℝ))) C hL hpair'
  have hb : I/(4*(P.card:ℝ)) ≤ (B.card:ℝ) := renBushCenters_degree P T R hp
  have hprod := (mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ I/(8*(T.card:ℝ)))).trans hcount
  have he : I/(8*(T.card:ℝ))*(I/(4*(P.card:ℝ))) = I^2/(32*(P.card:ℝ)*T.card) := by
    field_simp [hp0.ne',ht0.ne']; ring
  rw [he] at hprod
  have h := (div_le_iff₀ (by positivity : 0 < 32*(P.card:ℝ)*T.card)).mp hprod
  change I^2/(32*(P.card:ℝ)*T.card*C) ≤ (U.card:ℝ)
  apply (div_le_iff₀ (by positivity : 0 < 32*(P.card:ℝ)*T.card*C)).mpr
  convert h using 1 <;> ring

end
end Falconer


/-! Nonconcentration is proved for the selected high-degree P′,
by charging each of its band points to the same original incidence
relation. This is the bridge from the dyadic plate-incidence estimate. -/
open Finset
namespace Falconer
noncomputable section
open scoped BigOperators
variable {X Y : Type*} [DecidableEq X] [DecidableEq Y]

/-- Every P′ band point pays the original high-degree threshold.
The right hand side is exactly the original band incidence count,
not a different relation or a count of all P points alone. -/
theorem renBushPcut_band_charge (P : Finset X) (T : Finset Y) (R : X → Y → Prop)
    [DecidableRel R] (Band : X → Prop) [DecidablePred Band] :
    (((renBushPcut P T R).filter Band).card:ℝ) *
      (renBushInc P T R/(4*(P.card:ℝ))) ≤
      ∑ t ∈ T, ((P.filter fun p => R p t ∧ Band p).card:ℝ) := by
  classical
  let Q := (renBushPcut P T R).filter Band
  have hsub : Q ⊆ P.filter Band := filter_subset_filter _ (renBushPcut_subset P T R)
  calc
    _ = ∑ _p ∈ Q, renBushInc P T R/(4*(P.card:ℝ)) := by simp [Q]
    _ ≤ ∑ p ∈ Q, ((T.filter (R p)).card:ℝ) :=
      sum_le_sum fun p hp => renBushPcut_degree P T R (mem_filter.mp hp).1
    _ ≤ ∑ p ∈ P.filter Band, ((T.filter (R p)).card:ℝ) :=
      sum_le_sum_of_subset_of_nonneg hsub (fun p _ _ => by positivity)
    _ = renBushInc (P.filter Band) T R := (renBushInc_rows _ _ _).symm
    _ = _ := by
      rw [renBushInc_cols]
      apply sum_congr rfl
      intro t ht
      have he : (P.filter Band).filter (fun p => R p t) =
          P.filter (fun p => R p t ∧ Band p) := by
        ext p
        simp only [mem_filter]
        tauto
      rw [he]

theorem renBushPcut_band_card_upper (P : Finset X) (T : Finset Y) (R : X → Y → Prop)
    [DecidableRel R] (Band : X → Prop) [DecidablePred Band]
    (hP : P.Nonempty) (hI : 0 < renBushInc P T R) {J : ℝ}
    (hJ : (∑ t ∈ T, ((P.filter fun p => R p t ∧ Band p).card:ℝ)) ≤ J) :
    (((renBushPcut P T R).filter Band).card:ℝ) ≤
      4*(P.card:ℝ)*J/renBushInc P T R := by
  have hp : 0 < (P.card:ℝ) := by exact_mod_cast card_pos.mpr hP
  have h := (renBushPcut_band_charge P T R Band).trans hJ
  apply (le_div_iff₀ hI).mpr
  have h' := (div_le_iff₀ (by positivity : 0 < 4*(P.card:ℝ))).mp
    (show (((renBushPcut P T R).filter Band).card:ℝ)*renBushInc P T R/(4*(P.card:ℝ)) ≤ J by
      simpa only [mul_div_assoc] using h)
  convert h' using 1 <;> ring

/-- Normalize the band estimate by the actual size of P′, using its
retention size and the maximum original point degree M. -/
theorem renBushPcut_band_fraction (P : Finset X) (T : Finset Y) (R : X → Y → Prop)
    [DecidableRel R] (Band : X → Prop) [DecidablePred Band]
    (hP : P.Nonempty) (hI : 0 < renBushInc P T R) {M J : ℝ}
    (hM : 0 < M) (hJ0 : 0 ≤ J)
    (hdeg : ∀ p∈P, ((T.filter (R p)).card:ℝ) ≤ M)
    (hJ : (∑ t ∈ T, ((P.filter fun p => R p t ∧ Band p).card:ℝ)) ≤ J) :
    (((renBushPcut P T R).filter Band).card:ℝ) ≤
      (16*(P.card:ℝ)*M*J/(3*renBushInc P T R^2))*(renBushPcut P T R).card := by
  let I := renBushInc P T R
  let C := 16*(P.card:ℝ)*M*J/(3*I^2)
  have hC : 0 ≤ C := by dsimp [C]; change 0 ≤ _; positivity
  have hlow := renBushPcut_card_lower P T R hP hM hdeg
  calc
    _ ≤ 4*(P.card:ℝ)*J/I := renBushPcut_band_card_upper P T R Band hP hI hJ
    _ = C*(3*I/(4*M)) := by dsimp [C]; field_simp [hI.ne',hM.ne']; ring
    _ ≤ C*(renBushPcut P T R).card := mul_le_mul_of_nonneg_left hlow hC

/-- End-to-end selected P′ nonconcentration from the actual incidence
plate bound J and the separate geometric pair-incidence charge.
The loss factor is explicit, so a dyadic J(r) can be inserted directly. -/
theorem renBushPcut_band_fraction_from_pairs (P : Finset X) (T : Finset Y) (R : X → Y → Prop)
    [DecidableRel R] (Band : X → Prop) [DecidablePred Band]
    (Far : X → X → Prop) [DecidableRel Far]
    (hP : P.Nonempty) (hI : 0 < renBushInc P T R)
    {L C J : ℝ} (hL : 0 < L) (hC : 0 < C) (hJ0 : 0 ≤ J)
    (hfar : ∀ p∈P, ∀ t∈T, R p t →
      L ≤ ((P.filter fun q => R q t ∧ Far p q).card:ℝ))
    (hpair : ∀ p∈P, ∀ q∈P, Far p q →
      ((T.filter fun t => R p t ∧ R q t).card:ℝ) ≤ C)
    (hJ : (∑ t ∈ T, ((P.filter fun p => R p t ∧ Band p).card:ℝ)) ≤ J) :
    (((renBushPcut P T R).filter Band).card:ℝ) ≤
      (16*(P.card:ℝ)^2*C*J/(3*L*renBushInc P T R^2))*(renBushPcut P T R).card := by
  have hp : 0 < (P.card:ℝ) := by exact_mod_cast card_pos.mpr hP
  have hM : 0 < C*(P.card:ℝ)/L := by positivity
  have hdeg := renBush_maxdegree_from_pairs P T R Far hL hC.le hfar hpair
  have h := renBushPcut_band_fraction P T R Band hP hI hM hJ0 hdeg hJ
  convert h using 1 <;> field_simp [hL.ne',hI.ne'] <;> ring

end
end Falconer
