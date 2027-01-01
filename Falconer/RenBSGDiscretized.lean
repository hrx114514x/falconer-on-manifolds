import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic

/-! Dyadic cube addresses and the additive carry adapter for finite BSG.
Points stay in their original sets; retained addresses select entire cells. -/
open Set
namespace Falconer
noncomputable section

def renBSGAddr {d : ℕ} (δ : ℝ) (x : Fin d → ℝ) : Fin d → ℤ :=
  fun i => ⌊x i / δ⌋

def renBSGCell {d : ℕ} (δ : ℝ) (a : Fin d → ℤ) : Set (Fin d → ℝ) :=
  {x | ∀ i, (a i : ℝ)*δ ≤ x i ∧ x i < ((a i : ℝ)+1)*δ}

theorem renBSGAddr_cell {d : ℕ} {δ : ℝ} (hδ : 0 < δ)
    (x : Fin d → ℝ) (a : Fin d → ℤ) :
    renBSGAddr δ x = a ↔ x ∈ renBSGCell δ a := by
  constructor
  · intro h i
    have hi := congrFun h i
    have hl := Int.floor_le (x i / δ)
    have hu := Int.lt_floor_add_one (x i / δ)
    change ⌊x i / δ⌋ = a i at hi
    rw [hi] at hl hu
    exact ⟨(le_div_iff₀ hδ).mp hl,(div_lt_iff₀ hδ).mp hu⟩
  · intro h
    funext i
    apply Int.floor_eq_iff.mpr
    exact ⟨(le_div_iff₀ hδ).mpr (h i).1,(div_lt_iff₀ hδ).mpr (h i).2⟩

def renBSGCarry {d : ℕ} (b : Fin d → Bool) : Fin d → ℤ :=
  fun i => if b i then 1 else 0

theorem renBSGAddr_add_carry {d : ℕ} (δ : ℝ) (x y : Fin d → ℝ) :
    ∃ b : Fin d → Bool,
      renBSGAddr δ (x+y) = renBSGAddr δ x + renBSGAddr δ y + renBSGCarry b := by
  classical
  let b : Fin d → Bool := fun i => decide
    (⌊x i/δ + y i/δ⌋ = ⌊x i/δ⌋ + ⌊y i/δ⌋ + 1)
  refine ⟨b,?_⟩
  funext i
  change ⌊(x i+y i)/δ⌋ = ⌊x i/δ⌋ + ⌊y i/δ⌋ + (if b i then 1 else 0)
  rw [add_div]
  have h₁ := Int.le_floor_add (x i/δ) (y i/δ)
  have h₂ := Int.le_floor_add_floor (x i/δ) (y i/δ)
  by_cases h : ⌊x i/δ + y i/δ⌋ = ⌊x i/δ⌋ + ⌊y i/δ⌋ + 1
  · simp [b,h]
  · simp [b,h]
    omega

def renBSGCellEdge {d : ℕ} (δ : ℝ) (A B : Set (Fin d → ℝ))
    (R : (Fin d → ℝ) → (Fin d → ℝ) → Prop)
    (a b : Fin d → ℤ) : Prop :=
    ∃ x ∈ A, ∃ y ∈ B, R x y ∧ renBSGAddr δ x = a ∧ renBSGAddr δ y = b

def renBSGLift {d : ℕ} (δ : ℝ) (A : Set (Fin d → ℝ))
    (P : Finset (Fin d → ℤ)) : Set (Fin d → ℝ) :=
  {x | x ∈ A ∧ renBSGAddr δ x ∈ P}

theorem renBSGLift_edge {d : ℕ} (δ : ℝ) (A B : Set (Fin d → ℝ))
    (R : (Fin d → ℝ) → (Fin d → ℝ) → Prop)
    (P Q : Finset (Fin d → ℤ)) {a b : Fin d → ℤ}
    (ha : a ∈ P) (hb : b ∈ Q) (hR : renBSGCellEdge δ A B R a b) :
    ∃ x ∈ renBSGLift δ A P, ∃ y ∈ renBSGLift δ B Q,
      R x y ∧ renBSGAddr δ x = a ∧ renBSGAddr δ y = b := by
  obtain ⟨x,hx,y,hy,hr,hxa,hyb⟩ := hR
  exact ⟨x,⟨hx,by simpa [hxa] using ha⟩,y,⟨hy,by simpa [hyb] using hb⟩,hr,hxa,hyb⟩

/-- The lift does not delete points within selected cells. -/
theorem renBSGLift_cell {d : ℕ} (δ : ℝ) (A : Set (Fin d → ℝ))
    (P : Finset (Fin d → ℤ)) (x : Fin d → ℝ) :
    x ∈ renBSGLift δ A P ↔ x ∈ A ∧ renBSGAddr δ x ∈ P := Iff.rfl

theorem renBSGLift_subset {d : ℕ} (δ : ℝ) (A : Set (Fin d → ℝ))
    (P : Finset (Fin d → ℤ)) : renBSGLift δ A P ⊆ A := fun _ hx => hx.1

/-- Exact occupied-edge restriction: a selected edge is retained iff
it was originally occupied and both original addresses were selected. -/
theorem renBSGLift_edge_iff {d : ℕ} (δ : ℝ) (A B : Set (Fin d → ℝ))
    (R : (Fin d → ℝ) → (Fin d → ℝ) → Prop)
    (P Q : Finset (Fin d → ℤ)) (a b : Fin d → ℤ) :
    renBSGCellEdge δ (renBSGLift δ A P) (renBSGLift δ B Q) R a b ↔
      renBSGCellEdge δ A B R a b ∧ a ∈ P ∧ b ∈ Q := by
  constructor
  · rintro ⟨x,hx,y,hy,hr,hxa,hyb⟩
    exact ⟨⟨x,hx.1,y,hy.1,hr,hxa,hyb⟩,hxa ▸ hx.2,hyb ▸ hy.2⟩
  · rintro ⟨hr,ha,hb⟩
    exact renBSGLift_edge δ A B R P Q ha hb hr

/-- Actual original occupied address set lifts back to exactly the selected
address set, so no selected cell becomes empty. -/
theorem renBSGLift_addr_image {d : ℕ} (δ : ℝ) (A : Set (Fin d → ℝ))
    (P : Finset (Fin d → ℤ)) (hP : ∀ a ∈ P, ∃ x ∈ A, renBSGAddr δ x = a) :
    renBSGAddr δ '' (renBSGLift δ A P) = (P : Set (Fin d → ℤ)) := by
  ext a
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact hx.2
  · intro ha
    obtain ⟨x,hx,hxa⟩ := hP a ha
    exact ⟨x,⟨hx,by simpa [hxa] using ha⟩,hxa⟩

/-- Bounded real point sets have an exact finite set of occupied
half-open cell addresses. No representatives are needed for this fact. -/
theorem renBSGAddr_finite {d : ℕ} {δ : ℝ} (hδ : 0 < δ)
    (A : Set (Fin d → ℝ)) (M : ℝ)
    (hA : ∀ x ∈ A, ∀ i, |x i| ≤ M) :
    (renBSGAddr δ '' A).Finite := by
  let K : ℤ := ⌈M/δ⌉
  have hK : M/δ ≤ (K:ℝ) := Int.le_ceil _
  apply (Set.Finite.pi (t := fun _ : Fin d => Icc (-K) K) (fun _ => Set.finite_Icc _ _)).subset
  rintro a ⟨x,hx,rfl⟩ i hi
  have h := abs_le.mp (hA x hx i)
  change -K ≤ ⌊x i/δ⌋ ∧ ⌊x i/δ⌋ ≤ K
  refine ⟨Int.le_floor.mpr ?_,Int.floor_le_iff.mpr ?_⟩
  · rw [Int.cast_neg]
    have hb := div_le_div_of_nonneg_right h.1 hδ.le
    rw [neg_div] at hb
    linarith
  · have hb := div_le_div_of_nonneg_right h.2 hδ.le
    linarith

theorem renBSGAddr_finset {d : ℕ} {δ : ℝ} (hδ : 0 < δ)
    (A : Set (Fin d → ℝ)) (M : ℝ)
    (hA : ∀ x ∈ A, ∀ i, |x i| ≤ M) :
    ∃ P : Finset (Fin d → ℤ), ∀ a, a ∈ P ↔ ∃ x ∈ A, renBSGAddr δ x = a := by
  let h := renBSGAddr_finite hδ A M hA
  exact ⟨h.toFinset,fun a => by rw [Set.Finite.mem_toFinset]; rfl⟩

def renBSGSumPoints {d : ℕ} (A B : Set (Fin d → ℝ))
    (R : (Fin d → ℝ) → (Fin d → ℝ) → Prop) : Set (Fin d → ℝ) :=
    {z | ∃ x ∈ A, ∃ y ∈ B, R x y ∧ x+y=z}

/-- Original restricted sums also occupy a finite exact address set
whenever the two original point sets are coordinatewise bounded. -/
theorem renBSGSumAddr_finset {d : ℕ} {δ : ℝ} (hδ : 0 < δ)
    (A B : Set (Fin d → ℝ)) (R : (Fin d → ℝ) → (Fin d → ℝ) → Prop)
    (M N : ℝ) (hA : ∀ x ∈ A, ∀ i, |x i| ≤ M)
    (hB : ∀ y ∈ B, ∀ i, |y i| ≤ N) :
    ∃ S : Finset (Fin d → ℤ), ∀ a, a ∈ S ↔
      ∃ x ∈ A, ∃ y ∈ B, R x y ∧ renBSGAddr δ (x+y) = a := by
  have hbound : ∀ z ∈ renBSGSumPoints A B R, ∀ i, |z i| ≤ M+N := by
    rintro z ⟨x,hx,y,hy,hr,rfl⟩ i
    exact (abs_add_le _ _).trans (add_le_add (hA x hx i) (hB y hy i))
  obtain ⟨S,hS⟩ := renBSGAddr_finset hδ _ (M+N) hbound
  refine ⟨S,fun a => ?_⟩
  rw [hS]
  constructor
  · rintro ⟨z,⟨x,hx,y,hy,hr,rfl⟩,ha⟩
    exact ⟨x,hx,y,hy,hr,ha⟩
  · rintro ⟨x,hx,y,hy,hr,ha⟩
    exact ⟨x+y,⟨x,hx,y,hy,hr,rfl⟩,ha⟩

/-- The occupied-edge graph is constructed from the finite sets of cube
addresses by testing actual original witnesses, not chosen representatives. -/
def renBSGCellGraph {d : ℕ} (δ : ℝ) (A B : Set (Fin d → ℝ))
    (R : (Fin d → ℝ) → (Fin d → ℝ) → Prop)
    (P Q : Finset (Fin d → ℤ)) : Finset ((Fin d → ℤ) × (Fin d → ℤ)) := by
  classical
  exact (P.product Q).filter fun p => renBSGCellEdge δ A B R p.1 p.2

theorem renBSGCellGraph_mem {d : ℕ} (δ : ℝ) (A B : Set (Fin d → ℝ))
    (R : (Fin d → ℝ) → (Fin d → ℝ) → Prop)
    (P Q : Finset (Fin d → ℤ)) (p : (Fin d → ℤ) × (Fin d → ℤ)) :
    p ∈ renBSGCellGraph δ A B R P Q ↔
      (p.1 ∈ P ∧ p.2 ∈ Q) ∧ renBSGCellEdge δ A B R p.1 p.2 := by
  classical
  simp [renBSGCellGraph,Finset.mem_product]

theorem renBSGCellGraph_lift {d : ℕ} (δ : ℝ) (A B : Set (Fin d → ℝ))
    (R : (Fin d → ℝ) → (Fin d → ℝ) → Prop)
    (P Q : Finset (Fin d → ℤ)) :
    renBSGCellGraph δ (renBSGLift δ A P) (renBSGLift δ B Q) R P Q =
      renBSGCellGraph δ A B R P Q := by
  ext p
  rw [renBSGCellGraph_mem,renBSGCellGraph_mem,renBSGLift_edge_iff]
  tauto

def renBSGPredCarry {d : ℕ} (S : Finset (Fin d → ℤ)) : Finset (Fin d → ℤ) :=
  (S.product (Finset.univ : Finset (Fin d → Bool))).image fun p => p.1 - renBSGCarry p.2

def renBSGSuccCarry {d : ℕ} (S : Finset (Fin d → ℤ)) : Finset (Fin d → ℤ) :=
  (S.product (Finset.univ : Finset (Fin d → Bool))).image fun p => p.1 + renBSGCarry p.2

theorem renBSGPredCarry_card {d : ℕ} (S : Finset (Fin d → ℤ)) :
    (renBSGPredCarry S).card ≤ S.card * 2^d := by
  unfold renBSGPredCarry
  exact Finset.card_image_le.trans_eq (by simp [Fintype.card_fun])

theorem renBSGSuccCarry_card {d : ℕ} (S : Finset (Fin d → ℤ)) :
    (renBSGSuccCarry S).card ≤ S.card * 2^d := by
  unfold renBSGSuccCarry
  exact Finset.card_image_le.trans_eq (by simp [Fintype.card_fun])

/-- An integer restricted sum from an occupied original edge lies in one
of the carry predecessors of the actual real restricted sum addresses. -/
theorem renBSGCellEdge_sum_mem {d : ℕ} (δ : ℝ) (A B : Set (Fin d → ℝ))
    (R : (Fin d → ℝ) → (Fin d → ℝ) → Prop)
    (S : Finset (Fin d → ℤ))
    (hS : ∀ x ∈ A, ∀ y ∈ B, R x y → renBSGAddr δ (x+y) ∈ S)
    {a b : Fin d → ℤ} (hR : renBSGCellEdge δ A B R a b) :
    a+b ∈ renBSGPredCarry S := by
  obtain ⟨x,hx,y,hy,hr,hxa,hyb⟩ := hR
  obtain ⟨c,hc⟩ := renBSGAddr_add_carry δ x y
  rw [hxa,hyb] at hc
  apply Finset.mem_image.mpr
  refine ⟨(renBSGAddr δ (x+y),c),Finset.mem_product.mpr ⟨hS x hx y hy hr,Finset.mem_univ _⟩,?_⟩
  change renBSGAddr δ (x+y) - renBSGCarry c = a+b
  rw [hc,add_sub_cancel_right]

theorem renBSGCellEdge_sum_card {d : ℕ} (δ : ℝ) (A B : Set (Fin d → ℝ))
    (R : (Fin d → ℝ) → (Fin d → ℝ) → Prop)
    (S : Finset (Fin d → ℤ))
    (hS : ∀ x ∈ A, ∀ y ∈ B, R x y → renBSGAddr δ (x+y) ∈ S)
    (G : Finset ((Fin d → ℤ) × (Fin d → ℤ)))
    (hG : ∀ p ∈ G, renBSGCellEdge δ A B R p.1 p.2) :
    (G.image fun p => p.1+p.2).card ≤ S.card * 2^d := by
  have hsub : (G.image fun p => p.1+p.2) ⊆ renBSGPredCarry S := by
    intro z hz
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hz
    exact renBSGCellEdge_sum_mem δ A B R S hS (hG p hp)
  exact (Finset.card_le_card hsub).trans (renBSGPredCarry_card S)

theorem renBSGCellGraph_sum_card {d : ℕ} (δ : ℝ) (A B : Set (Fin d → ℝ))
    (R : (Fin d → ℝ) → (Fin d → ℝ) → Prop)
    (S P Q : Finset (Fin d → ℤ))
    (hS : ∀ x ∈ A, ∀ y ∈ B, R x y → renBSGAddr δ (x+y) ∈ S) :
    ((renBSGCellGraph δ A B R P Q).image fun p => p.1+p.2).card ≤ S.card * 2^d :=
  renBSGCellEdge_sum_card δ A B R S hS _ (fun p hp => (renBSGCellGraph_mem δ A B R P Q p).mp hp |>.2)

/-- Every real full sum of lifted original points occupies one of the
carry successor cells of the full integer sumset. -/
theorem renBSGLift_sum_mem {d : ℕ} (δ : ℝ) (A B : Set (Fin d → ℝ))
    (P Q : Finset (Fin d → ℤ)) {x y : Fin d → ℝ}
    (hx : x ∈ renBSGLift δ A P) (hy : y ∈ renBSGLift δ B Q) :
    renBSGAddr δ (x+y) ∈ renBSGSuccCarry ((P.product Q).image fun p => p.1+p.2) := by
  obtain ⟨c,hc⟩ := renBSGAddr_add_carry δ x y
  apply Finset.mem_image.mpr
  refine ⟨(renBSGAddr δ x + renBSGAddr δ y,c),Finset.mem_product.mpr ⟨?_,Finset.mem_univ _⟩,hc.symm⟩
  exact Finset.mem_image.mpr ⟨(renBSGAddr δ x,renBSGAddr δ y),Finset.mem_product.mpr ⟨hx.2,hy.2⟩,rfl⟩

theorem renBSGLift_sum_cover {d : ℕ} (δ : ℝ) (A B : Set (Fin d → ℝ))
    (P Q : Finset (Fin d → ℤ)) :
    ∃ S : Finset (Fin d → ℤ), S.card ≤ ((P.product Q).image fun p => p.1+p.2).card*2^d ∧
      ∀ x ∈ renBSGLift δ A P, ∀ y ∈ renBSGLift δ B Q, renBSGAddr δ (x+y) ∈ S :=
  ⟨_,renBSGSuccCarry_card _,fun x hx y hy => renBSGLift_sum_mem δ A B P Q hx hy⟩

theorem renBSG_negative_carry_smoke :
    (⌊(-0.4 : ℝ) + (-0.4 : ℝ)⌋ : ℤ) = ⌊(-0.4 : ℝ)⌋ + ⌊(-0.4 : ℝ)⌋ + 1 := by
  norm_num

end
end Falconer
