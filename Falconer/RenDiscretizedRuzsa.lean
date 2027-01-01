import Falconer.RenBSGDiscretized
import Mathlib.Combinatorics.Additive.PluenneckeRuzsa

/-! Integer address subtraction has precisely one negative carry per
coordinate. The finite additive Ruzsa inequality therefore transports
to actual occupied half-open cubes with a fixed dimension factor. -/
namespace Falconer
noncomputable section
open Set
open scoped Pointwise

theorem renBSGAddr_sub_carry {d : ℕ} (δ : ℝ) (x y : Fin d → ℝ) :
    ∃ b : Fin d → Bool,
      renBSGAddr δ (x-y) = renBSGAddr δ x - renBSGAddr δ y - renBSGCarry b := by
  classical
  let b : Fin d → Bool := fun i => decide (x i/δ-y i/δ <
    ((⌊x i/δ⌋ - ⌊y i/δ⌋ : ℤ):ℝ))
  refine ⟨b,?_⟩
  funext i
  change ⌊(x i-y i)/δ⌋ = ⌊x i/δ⌋ - ⌊y i/δ⌋ - (if b i then 1 else 0)
  rw [sub_div]
  have hx := Int.floor_le (x i/δ)
  have hy := Int.floor_le (y i/δ)
  have hx' := Int.lt_floor_add_one (x i/δ)
  have hy' := Int.lt_floor_add_one (y i/δ)
  by_cases h : x i/δ-y i/δ < ((⌊x i/δ⌋ - ⌊y i/δ⌋ : ℤ):ℝ)
  · simp [b,h]
    apply Int.floor_eq_iff.mpr
    push_cast at *
    simp [h]
    first | linarith | (constructor <;> linarith)
  · simp [b,h]
    apply Int.floor_eq_iff.mpr
    push_cast at *
    simp [h]
    first | linarith | (constructor <;> linarith)

def renBSGDiffPoints {d : ℕ} (A B : Set (Fin d → ℝ))
    (R : (Fin d → ℝ) → (Fin d → ℝ) → Prop) : Set (Fin d → ℝ) :=
  {z | ∃ x ∈ A, ∃ y ∈ B, R x y ∧ x - y = z}

/-- Bounded original restricted differences have a finite address set. -/
theorem renBSGDiffAddr_finset {d : ℕ} {δ : ℝ} (hδ : 0 < δ)
    (A B : Set (Fin d → ℝ)) (R : (Fin d → ℝ) → (Fin d → ℝ) → Prop)
    (M N : ℝ) (hA : ∀ x ∈ A, ∀ i, |x i| ≤ M)
    (hB : ∀ y ∈ B, ∀ i, |y i| ≤ N) :
    ∃ S : Finset (Fin d → ℤ), ∀ a, a ∈ S ↔
      ∃ x ∈ A, ∃ y ∈ B, R x y ∧ renBSGAddr δ (x-y) = a := by
  have hbound : ∀ z ∈ renBSGDiffPoints A B R, ∀ i, |z i| ≤ M+N := by
    rintro z ⟨x,hx,y,hy,hr,rfl⟩ i
    exact (abs_sub _ _).trans (add_le_add (hA x hx i) (hB y hy i))
  obtain ⟨S,hS⟩ := renBSGAddr_finset hδ _ (M+N) hbound
  refine ⟨S,fun a => ?_⟩
  rw [hS]
  constructor
  · rintro ⟨z,⟨x,hx,y,hy,hr,rfl⟩,hz⟩
    exact ⟨x,hx,y,hy,hr,hz⟩
  · rintro ⟨x,hx,y,hy,hr,hz⟩
    exact ⟨x-y,⟨x,hx,y,hy,hr,rfl⟩,hz⟩

def renBSGIntegerDiff {d : ℕ} (δ : ℝ) (A B : Set (Fin d → ℝ))
    (R : (Fin d → ℝ) → (Fin d → ℝ) → Prop)
    (P Q : Finset (Fin d → ℤ)) : Finset (Fin d → ℤ) := by
  classical
  exact ((P.product Q).filter fun p => renBSGCellEdge δ A B R p.1 p.2).image fun p => p.1-p.2

/-- Two-sided dimension-factor comparison with the integer restricted
differences. In the reverse direction an original witness supplies the
real difference; no cell representative is substituted. -/
theorem renBSGDiff_compare {d : ℕ} (δ : ℝ) (A B : Set (Fin d → ℝ))
    (R : (Fin d → ℝ) → (Fin d → ℝ) → Prop)
    (P Q S : Finset (Fin d → ℤ))
    (hP : ∀ x ∈ A, renBSGAddr δ x ∈ P)
    (hQ : ∀ y ∈ B, renBSGAddr δ y ∈ Q)
    (hS : ∀ a, a ∈ S ↔ ∃ x ∈ A, ∃ y ∈ B, R x y ∧ renBSGAddr δ (x-y) = a) :
    S.card ≤ (renBSGIntegerDiff δ A B R P Q).card*2^d ∧
    (renBSGIntegerDiff δ A B R P Q).card ≤ S.card*2^d := by
  classical
  constructor
  · apply le_trans (Finset.card_le_card (show S ⊆ renBSGPredCarry (renBSGIntegerDiff δ A B R P Q) from ?_))
      (renBSGPredCarry_card _)
    intro s hs
    obtain ⟨x,hx,y,hy,hr,hxy⟩ := (hS s).mp hs
    obtain ⟨b,hb⟩ := renBSGAddr_sub_carry δ x y
    unfold renBSGPredCarry
    refine Finset.mem_image.mpr ⟨(renBSGAddr δ x-renBSGAddr δ y,b),?_,?_⟩
    · refine Finset.mem_product.mpr ⟨?_,Finset.mem_univ _⟩
      unfold renBSGIntegerDiff
      exact Finset.mem_image.mpr ⟨(renBSGAddr δ x,renBSGAddr δ y),
        Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hP x hx,hQ y hy⟩,
          ⟨x,hx,y,hy,hr,rfl,rfl⟩⟩,rfl⟩
    · exact hb.symm.trans hxy
  · apply le_trans (Finset.card_le_card (show renBSGIntegerDiff δ A B R P Q ⊆
        renBSGSuccCarry S from ?_)) (renBSGSuccCarry_card _)
    intro z hz
    unfold renBSGIntegerDiff at hz
    obtain ⟨p,hp,hz⟩ := Finset.mem_image.mp hz
    obtain ⟨x,hx,y,hy,hr,hxp,hyp⟩ := (Finset.mem_filter.mp hp).2
    obtain ⟨b,hb⟩ := renBSGAddr_sub_carry δ x y
    unfold renBSGSuccCarry
    refine Finset.mem_image.mpr ⟨(renBSGAddr δ (x-y),b),
      Finset.mem_product.mpr ⟨(hS _).mpr ⟨x,hx,y,hy,hr,rfl⟩,Finset.mem_univ _⟩,?_⟩
    rw [hb,hxp,hyp,sub_add_cancel]
    exact hz

theorem renBSGIntegerDiff_full {d : ℕ} (δ : ℝ) (A B : Set (Fin d → ℝ))
    (P Q : Finset (Fin d → ℤ))
    (hP : ∀ a ∈ P, ∃ x ∈ A, renBSGAddr δ x = a)
    (hQ : ∀ a ∈ Q, ∃ y ∈ B, renBSGAddr δ y = a) :
    renBSGIntegerDiff δ A B (fun _ _ => True) P Q = P - Q := by
  classical
  ext z
  unfold renBSGIntegerDiff
  constructor
  · intro h
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp h
    have hh := Finset.mem_product.mp (Finset.mem_filter.mp hp).1
    exact Finset.mem_sub.mpr ⟨p.1,hh.1,p.2,hh.2,rfl⟩
  · intro h
    obtain ⟨a,ha,b,hb,rfl⟩ := Finset.mem_sub.mp h
    obtain ⟨x,hx,hxa⟩ := hP a ha
    obtain ⟨y,hy,hyb⟩ := hQ b hb
    exact Finset.mem_image.mpr ⟨(a,b),Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨ha,hb⟩,⟨x,hx,y,hy,trivial,hxa,hyb⟩⟩,rfl⟩

/-- Ren's discretized Ruzsa triangle, with explicit constant 2^(3d)
for actual half-open occupied cells. No finiteness of original points. -/
theorem renDiscretizedRuzsa_triangle {d : ℕ} (δ : ℝ) (A B C : Set (Fin d → ℝ))
    (P Q U S T V : Finset (Fin d → ℤ))
    (hP : ∀ a, a ∈ P ↔ ∃ x ∈ A, renBSGAddr δ x = a)
    (hQ : ∀ a, a ∈ Q ↔ ∃ x ∈ B, renBSGAddr δ x = a)
    (hU : ∀ a, a ∈ U ↔ ∃ x ∈ C, renBSGAddr δ x = a)
    (hS : ∀ a, a ∈ S ↔ ∃ x ∈ A, ∃ y ∈ C, renBSGAddr δ (x-y) = a)
    (hT : ∀ a, a ∈ T ↔ ∃ x ∈ A, ∃ y ∈ B, renBSGAddr δ (x-y) = a)
    (hV : ∀ a, a ∈ V ↔ ∃ x ∈ B, ∃ y ∈ C, renBSGAddr δ (x-y) = a) :
    Q.card*S.card ≤ 2^(3*d)*T.card*V.card := by
  classical
  have comp (X Y : Set (Fin d → ℝ)) (I J L : Finset (Fin d → ℤ))
      (hI : ∀ a, a ∈ I ↔ ∃ x ∈ X, renBSGAddr δ x = a)
      (hJ : ∀ a, a ∈ J ↔ ∃ y ∈ Y, renBSGAddr δ y = a)
      (hL : ∀ a, a ∈ L ↔ ∃ x ∈ X, ∃ y ∈ Y, renBSGAddr δ (x-y) = a) :
      L.card ≤ (I-J).card*2^d ∧ (I-J).card ≤ L.card*2^d := by
    have h := renBSGDiff_compare δ X Y (fun _ _ => True) I J L
      (fun x hx => (hI _).mpr ⟨x,hx,rfl⟩) (fun y hy => (hJ _).mpr ⟨y,hy,rfl⟩)
      (by intro a; simpa using hL a)
    rw [renBSGIntegerDiff_full δ X Y I J
      (fun a ha => (hI a).mp ha) (fun a ha => (hJ a).mp ha)] at h
    exact h
  have hAC := (comp A C P U S hP hU hS).1
  have hAB := (comp A B P Q T hP hQ hT).2
  have hBC := (comp B C Q U V hQ hU hV).2
  have hsym : (U-Q).card = (Q-U).card := by
    have he : -(U-Q) = Q-U := by
      ext z
      rw [Finset.mem_neg,Finset.mem_sub]
      constructor
      · rintro ⟨v,hv,hz⟩
        obtain ⟨u,hu,q,hq,rfl⟩ := Finset.mem_sub.mp hv
        exact ⟨q,hq,u,hu,by rw [← neg_sub]; exact hz⟩
      · rintro ⟨q,hq,u,hu,h⟩
        exact ⟨u-q,Finset.mem_sub.mpr ⟨u,hu,q,hq,rfl⟩,by rw [neg_sub,h]⟩
    rw [← he,Finset.card_neg]
  have hr := Finset.ruzsa_triangle_inequality_sub_sub_sub P Q U
  rw [hsym] at hr
  calc
    _ ≤ Q.card*((P-U).card*2^d) := Nat.mul_le_mul_left _ hAC
    _ = ((P-U).card*Q.card)*2^d := by ring
    _ ≤ ((P-Q).card*(Q-U).card)*2^d := Nat.mul_le_mul_right _ hr
    _ ≤ ((T.card*2^d)*(V.card*2^d))*2^d := Nat.mul_le_mul_right _ (Nat.mul_le_mul hAB hBC)
    _ = _ := by rw [show 3*d = d+d+d by omega,pow_add,pow_add]; ring

end
end Falconer
