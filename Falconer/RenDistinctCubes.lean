import Falconer.FrostmanHalfOpen
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! Removing repeated sample labels in the straight incidence sampling
argument. A representative is always an actual sample point of its unique
half-open cube. Larger tests count occupied cubes, not repeated labels. -/

namespace Falconer
namespace FrostmanCube

open Classical Set Metric
open scoped BigOperators

noncomputable section
variable {d : ℕ} {ι : Type*}

/-- Assign each sample in the root cube to its unique half-open descendant. -/
def renAddress (C : FrostmanCube d) (j : ℕ) (x : Fin d → ℝ)
    (hx : x ∈ C.carrier) : List (Fin d → Bool) :=
  Classical.choose (C.exists_descend hx j)

theorem renAddress_length (C : FrostmanCube d) (j : ℕ) (x : Fin d → ℝ)
    (hx : x ∈ C.carrier) : (C.renAddress j x hx).length = j :=
  (Classical.choose_spec (C.exists_descend hx j)).1

theorem renAddress_mem (C : FrostmanCube d) (j : ℕ) (x : Fin d → ℝ)
    (hx : x ∈ C.carrier) : x ∈ (C.descend (C.renAddress j x hx)).carrier :=
  (Classical.choose_spec (C.exists_descend hx j)).2

theorem renAddress_eq_iff (C : FrostmanCube d) (j : ℕ)
    (x : Fin d → ℝ) (hx : x ∈ C.carrier) (a : List (Fin d → Bool))
    (ha : a.length = j) :
    C.renAddress j x hx = a ↔ x ∈ (C.descend a).carrier := by
  constructor
  · intro h
    rw [← h]
    exact C.renAddress_mem j x hx
  · intro h
    exact C.descend_eq_of_mem _ _ ((C.renAddress_length j x hx).trans ha.symm)
      (C.renAddress_mem j x hx) h

def renOccupied (C : FrostmanCube d) (j : ℕ) (I : Finset ι)
    (x : ι → Fin d → ℝ) (hx : ∀ i, x i ∈ C.carrier) :
    Finset (List (Fin d → Bool)) :=
  I.image (fun i => C.renAddress j (x i) (hx i))

theorem renOccupied_length (C : FrostmanCube d) (j : ℕ) (I : Finset ι)
    (x : ι → Fin d → ℝ) (hx : ∀ i, x i ∈ C.carrier)
    {a : List (Fin d → Bool)} (ha : a ∈ C.renOccupied j I x hx) : a.length = j := by
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp ha
  exact C.renAddress_length j (x i) (hx i)

theorem renOccupied_iff (C : FrostmanCube d) (j : ℕ) (I : Finset ι)
    (x : ι → Fin d → ℝ) (hx : ∀ i, x i ∈ C.carrier)
    {a : List (Fin d → Bool)} :
    a ∈ C.renOccupied j I x hx ↔
      a.length = j ∧ ∃ i ∈ I, x i ∈ (C.descend a).carrier := by
  constructor
  · intro h
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp h
    exact ⟨C.renAddress_length j (x i) (hx i), i, hi, C.renAddress_mem j (x i) (hx i)⟩
  · rintro ⟨ha,i,hi,hmem⟩
    exact Finset.mem_image.mpr ⟨i,hi,(C.renAddress_eq_iff j (x i) (hx i) a ha).mpr hmem⟩

/-- No arbitrary point is introduced at the deduplication stage. -/
theorem renOccupied_representatives (C : FrostmanCube d) (j : ℕ) (I : Finset ι)
    (x : ι → Fin d → ℝ) (hx : ∀ i, x i ∈ C.carrier) :
    ∃ rep : C.renOccupied j I x hx → ι, Function.Injective rep ∧
      ∀ a, rep a ∈ I ∧ x (rep a) ∈ (C.descend a.val).carrier := by
  have h (a : C.renOccupied j I x hx) :=
    ((C.renOccupied_iff j I x hx).mp a.property).2
  choose rep hrep using h
  refine ⟨rep, ?_, hrep⟩
  intro a b hab
  apply Subtype.ext
  exact C.descend_eq_of_mem _ _
    ((C.renOccupied_length j I x hx a.property).trans
      (C.renOccupied_length j I x hx b.property).symm)
    (hrep a).2 (by rw [hab]; exact (hrep b).2)

/-- Every occupied fine cube has at most M original labels. -/
theorem renOccupied_card_lower (C : FrostmanCube d) (j : ℕ) (I : Finset ι)
    (x : ι → Fin d → ℝ) (hx : ∀ i, x i ∈ C.carrier) (M : ℕ)
    (hM : ∀ a ∈ C.renOccupied j I x hx,
      (I.filter fun i => x i ∈ (C.descend a).carrier).card ≤ M) :
    I.card ≤ M * (C.renOccupied j I x hx).card := by
  classical
  apply Finset.card_le_mul_card_image I M
  intro a ha
  refine (Finset.card_le_card ?_).trans (hM a ha)
  intro i hi
  obtain ⟨hi,he⟩ := Finset.mem_filter.mp hi
  exact Finset.mem_filter.mpr ⟨hi,(C.renAddress_eq_iff j (x i) (hx i) a
    (C.renOccupied_length j I x hx ha)).mp he⟩

/-- A fine cube is contained in an open ball of twice its side about
its origin, including points on its included boundaries. -/
theorem renCube_subset_ball (C : FrostmanCube d) :
    C.carrier ⊆ ball C.origin (2*C.side) := by
  intro p hp
  exact (C.dist_le_side hp C.origin_mem).trans_lt (by linarith [C.pos])

/-- Fine-cell multiplicities follow from the ball test. -/
theorem renOccupied_card_lower_of_ball (C : FrostmanCube d) (j : ℕ) (I : Finset ι)
    (x : ι → Fin d → ℝ) (hx : ∀ i, x i ∈ C.carrier) (M : ℕ)
    (hM : ∀ z : Fin d → ℝ,
      (I.filter fun i => x i ∈ ball z (2*(C.side/2^j))).card ≤ M) :
    I.card ≤ M * (C.renOccupied j I x hx).card := by
  classical
  apply C.renOccupied_card_lower j I x hx M
  intro a ha
  refine (Finset.card_le_card ?_).trans (hM (C.descend a).origin)
  intro i hi
  obtain ⟨hi,he⟩ := Finset.mem_filter.mp hi
  refine Finset.mem_filter.mpr ⟨hi, ?_⟩
  have h := (C.descend a).renCube_subset_ball he
  rwa [descend_side, C.renOccupied_length j I x hx ha] at h

/-- A hit cube has a sampled representative in the enlarged ball, not
necessarily in the smaller test ball itself. -/
theorem renOccupied_hit_card (C : FrostmanCube d) (j : ℕ) (I : Finset ι)
    (x : ι → Fin d → ℝ) (hx : ∀ i, x i ∈ C.carrier)
    (z : Fin d → ℝ) (r : ℝ) :
    ((C.renOccupied j I x hx).filter fun a =>
      ((C.descend a).carrier ∩ ball z r).Nonempty).card ≤
      (I.filter fun i => x i ∈ ball z (r + C.side/2^j)).card := by
  classical
  let J := I.filter fun i => x i ∈ ball z (r + C.side/2^j)
  refine (Finset.card_le_card (show _ ⊆ C.renOccupied j J x hx from ?_)).trans
    Finset.card_image_le
  intro a ha
  obtain ⟨ho,p,hp,hball⟩ := Finset.mem_filter.mp ha
  obtain ⟨hdepth,i,hi,hxi⟩ := (C.renOccupied_iff j I x hx).mp ho
  apply (C.renOccupied_iff j J x hx).mpr
  refine ⟨hdepth,i,Finset.mem_filter.mpr ⟨hi,?_⟩,hxi⟩
  have hd := (C.descend a).dist_le_side hxi hp
  rw [descend_side,hdepth] at hd
  exact lt_of_le_of_lt (dist_triangle (x i) p z) (by
    exact (add_lt_add_of_le_of_lt hd hball).trans_eq (add_comm _ _))

/-- Relative counting after duplicate removal costs the initial multiplicity
and the occupancy loss. This is the two factors in the δ^{-8u} loss. -/
theorem renOccupied_relative_bound (C : FrostmanCube d) (j : ℕ) (I : Finset ι)
    (x : ι → Fin d → ℝ) (hx : ∀ i, x i ∈ C.carrier)
    (M : ℕ) (L w : ℝ) (hL : 0 ≤ L) (hw : 0 ≤ w)
    (hm : I.card ≤ M * (C.renOccupied j I x hx).card)
    (z : Fin d → ℝ) (r : ℝ)
    (ht : ((I.filter fun i => x i ∈ ball z (r + C.side/2^j)).card : ℝ)
      ≤ L * I.card * w) :
    (((C.renOccupied j I x hx).filter fun a =>
      ((C.descend a).carrier ∩ ball z r).Nonempty).card : ℝ) ≤
      (L * M) * (C.renOccupied j I x hx).card * w := by
  classical
  have hh := C.renOccupied_hit_card j I x hx z r
  have hh' : (((C.renOccupied j I x hx).filter fun a =>
      ((C.descend a).carrier ∩ ball z r).Nonempty).card : ℝ) ≤
      ((I.filter fun i => x i ∈ ball z (r + C.side/2^j)).card : ℝ) := by
    exact_mod_cast hh
  have hm' : (I.card : ℝ) ≤ (M : ℝ) * (C.renOccupied j I x hx).card := by
    exact_mod_cast hm
  calc
    _ ≤ _ := hh'
    _ ≤ _ := ht
    _ ≤ L * ((M : ℝ) * (C.renOccupied j I x hx).card) * w :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm' hL) hw
    _ = _ := by ring

/-- Multiplying the two absolute sampling losses gives the precise power
used in the relative Ren counting inequality. -/
theorem renCube_two_sampling_losses {δ u L M A B : ℝ}
    (hδ : 0 < δ) (hM : 0 ≤ M) (hA : 0 ≤ A)
    (h1 : L ≤ A * δ ^ (-4*u)) (h2 : M ≤ B * δ ^ (-4*u)) :
    L*M ≤ (A*B) * δ ^ (-8*u) := by
  calc
    L*M ≤ (A * δ ^ (-4*u)) * (B * δ ^ (-4*u)) :=
      mul_le_mul h1 h2 hM (mul_nonneg hA (Real.rpow_nonneg hδ.le _))
    _ = (A * B) * (δ ^ (-4*u) * δ ^ (-4*u)) := by ring
    _ = (A * B) * δ ^ (-8*u) := by
      rw [← Real.rpow_add hδ]
      congr 2; ring

/-- Smoke test: duplicated labels on the splitting boundary select exactly
one occupied cube, the upper half, rather than both adjacent cells. -/
theorem renCube_midpoint_duplicate_smoke :
    let C : FrostmanCube 1 := ⟨fun _ => 0,1,by norm_num⟩
    let x : Fin 2 → Fin 1 → ℝ := fun _ _ => 1/2
    let hx : ∀ i, x i ∈ C.carrier := by
      intro i k
      norm_num [carrier,C,x]
    C.renOccupied 1 Finset.univ x hx = {[(fun _ => true)]} := by
  dsimp only
  ext a
  rw [renOccupied_iff]
  constructor
  · rintro ⟨ha,i,hi,hmem⟩
    apply Finset.mem_singleton.mpr
    apply descend_eq_of_mem _ a [(fun _ => true)] (by simpa using ha) hmem
    intro k
    norm_num [descend,child,carrier]

  · intro h
    simp only [Finset.mem_singleton] at h
    subst a
    refine ⟨by simp,0,Finset.mem_univ _,?_⟩
    intro k
    norm_num [descend,child,carrier]

end
end FrostmanCube
end Falconer
