import Falconer.RenBSGDiscretized
import Mathlib.Analysis.Normed.Group.Constructions
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! Exact bounded multiplicity comparison between cube addresses and
balls. The max metric comparison is dimension-uniform up to 3^d. -/
open Set Metric
namespace Falconer
noncomputable section

def renBSGNeighbors {d : ℕ} (a : Fin d → ℤ) : Finset (Fin d → ℤ) :=
    (Finset.univ : Finset (Fin d → Fin 3)).image fun j i => a i + (j i : ℤ) - 1

theorem renBSGNeighbors_card {d : ℕ} (a : Fin d → ℤ) :
     (renBSGNeighbors a).card ≤ 3^d := by
  unfold renBSGNeighbors
  exact Finset.card_image_le.trans_eq (by simp [Fintype.card_fun])

theorem renBSGNeighbors_mem {d : ℕ} (a b : Fin d → ℤ)
    (h : ∀ i, a i - 1 ≤ b i ∧ b i ≤ a i + 1) :
    b ∈ renBSGNeighbors a := by
  classical
  let j : Fin d → Fin 3 := fun i => ⟨(b i - a i + 1).toNat,by
    have hh := h i
    omega⟩
  apply Finset.mem_image.mpr
  refine ⟨j,Finset.mem_univ _,?_⟩
  funext i
  change a i + (((b i - a i + 1).toNat : ℕ):ℤ) - 1 = b i
  rw [Int.toNat_of_nonneg (by have hh := h i; omega)]
  omega

theorem renBSGAddr_neighbors {d : ℕ} {δ : ℝ} (hδ : 0 < δ)
    (x c : Fin d → ℝ) (h : ∀ i, |x i - c i| ≤ δ) :
    renBSGAddr δ x ∈ renBSGNeighbors (renBSGAddr δ c) := by
  apply renBSGNeighbors_mem
  intro i
  obtain ⟨hl,hu⟩ := abs_le.mp (h i)
  have hl' : c i/δ - 1 ≤ x i/δ := by
    apply (le_div_iff₀ hδ).mpr
    rw [sub_mul,div_mul_cancel₀ _ hδ.ne',one_mul]
    linarith
  have hu' : x i/δ ≤ c i/δ + 1 := by
    apply (div_le_iff₀ hδ).mpr
    rw [add_mul,div_mul_cancel₀ _ hδ.ne',one_mul]
    linarith
  have h₁ := Int.floor_le_floor hl'
  have h₂ := Int.floor_le_floor hu'
  rw [Int.floor_sub_one] at h₁
  rw [Int.floor_add_one] at h₂
  exact ⟨h₁,h₂⟩

def renBSGBallAddressCover {d : ℕ} (δ : ℝ)
    (C : Finset (Fin d → ℝ)) : Finset (Fin d → ℤ) :=
  C.biUnion fun c => renBSGNeighbors (renBSGAddr δ c)

theorem renBSGBallAddressCover_card {d : ℕ} (δ : ℝ)
    (C : Finset (Fin d → ℝ)) :
    (renBSGBallAddressCover δ C).card ≤ C.card*3^d := by
  unfold renBSGBallAddressCover
  calc
    _ ≤ ∑ c ∈ C, (renBSGNeighbors (renBSGAddr δ c)).card := Finset.card_biUnion_le
    _ ≤ ∑ _c ∈ C, 3^d := Finset.sum_le_sum fun _ _ => renBSGNeighbors_card _
    _ = _ := by simp [Nat.mul_comm]

theorem renBSGBallAddressCover_mem {d : ℕ} {δ : ℝ} (hδ : 0 < δ)
    (C : Finset (Fin d → ℝ)) (x : Fin d → ℝ)
    (hC : ∃ c ∈ C, ∀ i, |x i-c i| ≤ δ) :
    renBSGAddr δ x ∈ renBSGBallAddressCover δ C := by
  obtain ⟨c,hc,hx⟩ := hC
  exact Finset.mem_biUnion.mpr ⟨c,hc,renBSGAddr_neighbors hδ x c hx⟩

/-- A finite cover by max-norm closed δ-balls covers at most 3^d times
as many occupied half-open δ addresses. -/
theorem renBSGAddr_maxBall_cover {d : ℕ} {δ : ℝ} (hδ : 0 < δ)
    (A : Set (Fin d → ℝ)) (C : Finset (Fin d → ℝ))
    (hC : ∀ x ∈ A, ∃ c ∈ C, dist x c ≤ δ)
    (P : Finset (Fin d → ℤ))
    (hP : ∀ a ∈ P, ∃ x ∈ A, renBSGAddr δ x = a) :
    P.card ≤ C.card*3^d := by
  apply (Finset.card_le_card (show P ⊆ renBSGBallAddressCover δ C from ?_)).trans
    (renBSGBallAddressCover_card δ C)
  intro a ha
  obtain ⟨x,hx,rfl⟩ := hP a ha
  obtain ⟨c,hc,hd⟩ := hC x hx
  apply renBSGBallAddressCover_mem hδ C x
  refine ⟨c,hc,?_⟩
  rw [dist_eq_norm] at hd
  intro i
  simpa [Real.norm_eq_abs] using (pi_norm_le_iff_of_nonneg hδ.le).mp hd i

/-- Each occupied cell lies in one max-norm ball, centered at its
actual lower corner. -/
theorem renBSGCell_maxBall {d : ℕ} {δ : ℝ} (hδ : 0 < δ)
    (a : Fin d → ℤ) (x : Fin d → ℝ) (hx : x ∈ renBSGCell δ a) :
    dist x (fun i => (a i:ℝ)*δ) ≤ δ := by
  rw [dist_eq_norm,pi_norm_le_iff_of_nonneg hδ.le]
  intro i
  have hh := hx i
  change ‖x i - (a i:ℝ)*δ‖ ≤ δ
  rw [Real.norm_eq_abs,abs_le]
  constructor <;> nlinarith

theorem renBSGAddr_maxBall_centers {d : ℕ} {δ : ℝ} (hδ : 0 < δ)
    (A : Set (Fin d → ℝ)) (P : Finset (Fin d → ℤ))
    (hP : ∀ x ∈ A, renBSGAddr δ x ∈ P) :
    ∃ C : Finset (Fin d → ℝ), C.card ≤ P.card ∧
      ∀ x ∈ A, ∃ c ∈ C, dist x c ≤ δ := by
  refine ⟨P.image (fun a i => (a i:ℝ)*δ),Finset.card_image_le,?_⟩
  intro x hx
  refine ⟨_,Finset.mem_image.mpr ⟨renBSGAddr δ x,hP x hx,rfl⟩,?_⟩
  exact renBSGCell_maxBall hδ _ _ ((renBSGAddr_cell hδ x _).mp rfl)

/-- Euclidean ball inclusion into the coordinatewise δ box. -/
theorem renBSGEuc_dist_coord {d : ℕ} (x y : EuclideanSpace ℝ (Fin d)) {δ : ℝ}
    (h : dist x y ≤ δ) (i : Fin d) : |x i-y i| ≤ δ := by
  rw [dist_eq_norm] at h
  exact (by simpa [PiLp.sub_apply,Real.norm_eq_abs] using PiLp.norm_apply_le (x-y) i : |x i-y i| ≤ ‖x-y‖).trans h

/-- A Euclidean ball cover likewise meets at most 3^d cells per ball. -/
theorem renBSGAddr_eucBall_cover {d : ℕ} {δ : ℝ} (hδ : 0 < δ)
    (A : Set (EuclideanSpace ℝ (Fin d))) (C : Finset (EuclideanSpace ℝ (Fin d)))
    (hC : ∀ x ∈ A, ∃ c ∈ C, dist x c ≤ δ)
    (P : Finset (Fin d → ℤ))
    (hP : ∀ a ∈ P, ∃ x ∈ A, renBSGAddr δ (fun i => x i) = a) :
    P.card ≤ C.card*3^d := by
  let D := C.image fun x i => x i
  have hsub : P ⊆ renBSGBallAddressCover δ D := by
    intro a ha
    obtain ⟨x,hx,rfl⟩ := hP a ha
    obtain ⟨c,hc,hd⟩ := hC x hx
    exact renBSGBallAddressCover_mem hδ D _ ⟨fun i => c i,Finset.mem_image.mpr ⟨c,hc,rfl⟩,
      renBSGEuc_dist_coord x c hd⟩
  exact ((Finset.card_le_card hsub).trans (renBSGBallAddressCover_card δ D)).trans
    (Nat.mul_le_mul_right _ Finset.card_image_le)

/-- A cell can be subdivided into (d+1)^d smaller boxes. Each of these
is contained in a Euclidean δ-ball; this comparison does not require
volume bounds or a choice of original sample representatives. -/
theorem renBSGAddr_eucBall_centers {d : ℕ} {δ : ℝ} (hδ : 0 < δ)
    (A : Set (EuclideanSpace ℝ (Fin d))) (P : Finset (Fin d → ℤ))
    (hP : ∀ x ∈ A, renBSGAddr δ (fun i => x i) ∈ P) :
    ∃ C : Finset (EuclideanSpace ℝ (Fin d)),
      C.card ≤ P.card*(d+1)^d ∧ ∀ x ∈ A, ∃ c ∈ C, dist x c ≤ δ := by
  classical
  let t : ℝ := δ/(d+1:ℕ)
  have ht : 0 < t := by dsimp [t]; positivity
  let center : ((Fin d → ℤ) × (Fin d → Fin (d+1))) → EuclideanSpace ℝ (Fin d) :=
    fun p => (WithLp.equiv 2 (Fin d → ℝ)).symm (fun i => (p.1 i:ℝ)*δ+(p.2 i:ℕ)*t)
  let C := (P.product (Finset.univ : Finset (Fin d → Fin (d+1)))).image center
  refine ⟨C,Finset.card_image_le.trans_eq (by simp [Fintype.card_fun]),?_⟩
  intro x hx
  let a := renBSGAddr δ (fun i => x i)
  have ha : a ∈ P := hP x hx
  have hcell := (renBSGAddr_cell hδ (fun i => x i) a).mp rfl
  have hb (i : Fin d) : 0 ≤ (x i-(a i:ℝ)*δ)/t ∧
      (x i-(a i:ℝ)*δ)/t < (d+1:ℕ) := by
    have hi := hcell i
    refine ⟨div_nonneg (by linarith [hi.1]) ht.le,(div_lt_iff₀ ht).mpr ?_⟩
    have he : ((d+1:ℕ):ℝ)*t = δ := by dsimp [t]; field_simp
    rw [he]
    nlinarith [hi.2]
  let j : Fin d → Fin (d+1) := fun i =>
    ⟨⌊(x i-(a i:ℝ)*δ)/t⌋₊,(Nat.floor_lt (hb i).1).mpr (hb i).2⟩
  refine ⟨center (a,j),Finset.mem_image.mpr ⟨(a,j),Finset.mem_product.mpr ⟨ha,Finset.mem_univ _⟩,rfl⟩,?_⟩
  have hd (i : Fin d) : |x i-center (a,j) i| ≤ t := by
    have hl := Nat.floor_le (hb i).1
    have hu := Nat.lt_floor_add_one ((x i-(a i:ℝ)*δ)/t)
    have hl' := (le_div_iff₀ ht).mp hl
    have hu' := (div_lt_iff₀ ht).mp hu
    change |x i-((a i:ℝ)*δ+((j i:ℕ):ℝ)*t)| ≤ t
    dsimp [j]
    rw [abs_le]
    constructor <;> nlinarith
  rw [dist_eq_norm]
  have hs : ‖x-center (a,j)‖^2 ≤ (d:ℝ)*t^2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    calc
      _ ≤ ∑ _i : Fin d, t^2 := Finset.sum_le_sum (fun i _ => by
        simp only [PiLp.sub_apply,Real.norm_eq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hd i) 2)
      _ = _ := by simp [mul_comm]
  have htδ : (d+1:ℕ)*t = δ := by dsimp [t]; field_simp
  have hpow : (d:ℝ)*t^2 ≤ δ^2 := by
    rw [← htδ]
    push_cast
    nlinarith [sq_nonneg t, mul_nonneg (Nat.cast_nonneg (α:=ℝ) d) (sq_nonneg t),
      mul_nonneg (sq_nonneg (d:ℝ)) (sq_nonneg t)]
  nlinarith [hs.trans hpow,norm_nonneg (x-center (a,j))]

end
end Falconer
