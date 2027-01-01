import Falconer.RenDiscretizedRuzsa
import Falconer.RenScalarClosure
import Falconer.RenScalarPerturb

/-! Actual Euclidean covering-number triangle and dilation estimates for
Ren §3.4. All address sets are occupied by original points. -/
open Set Finset
open scoped Pointwise
namespace Falconer
noncomputable section

def renSliceBounded {d : ℕ} (X : Set (RenScalarSpace d)) : Prop :=
  ∃ M : ℝ, ∀ x∈X, ∀ i, |x i| ≤ M

theorem renSliceBounded_cover {d : ℕ} {δ : ℝ} (hδ : 0 < δ)
    {X : Set (RenScalarSpace d)} (hX : renSliceBounded X) :
    ∃ C : Finset (RenScalarSpace d), renBSGFiniteBallCover δ X C := by
  obtain ⟨M,hM⟩ := hX
  exact renScalarFiniteCover hδ X M hM

theorem renSliceBounded_add {d : ℕ} {X Y : Set (RenScalarSpace d)}
    (hX : renSliceBounded X) (hY : renSliceBounded Y) : renSliceBounded (X+Y) := by
  obtain ⟨M,hM⟩ := hX
  obtain ⟨N,hN⟩ := hY
  refine ⟨M+N,?_⟩
  rintro _ ⟨x,hx,y,hy,rfl⟩ i
  exact (abs_add_le _ _).trans (add_le_add (hM x hx i) (hN y hy i))

theorem renSliceBounded_sub {d : ℕ} {X Y : Set (RenScalarSpace d)}
    (hX : renSliceBounded X) (hY : renSliceBounded Y) : renSliceBounded (X-Y) := by
  obtain ⟨M,hM⟩ := hX
  obtain ⟨N,hN⟩ := hY
  refine ⟨M+N,?_⟩
  rintro _ ⟨x,hx,y,hy,rfl⟩ i
  exact (abs_sub _ _).trans (add_le_add (hM x hx i) (hN y hy i))

theorem renSliceBounded_neg {d : ℕ} {X : Set (RenScalarSpace d)}
    (hX : renSliceBounded X) : renSliceBounded (-X) := by
  obtain ⟨M,hM⟩ := hX
  refine ⟨M,?_⟩
  rintro x hx i
  have h : -x ∈ X := Set.mem_neg.mp hx
  simpa only [PiLp.neg_apply,abs_neg] using hM (-x) h i

theorem renSliceBounded_smul {d : ℕ} {X : Set (RenScalarSpace d)}
    (hX : renSliceBounded X) (a : ℝ) : renSliceBounded (a • X) := by
  obtain ⟨M,hM⟩ := hX
  refine ⟨|a| * M,?_⟩
  rintro _ ⟨x,hx,rfl⟩ i
  simp only [PiLp.smul_apply,smul_eq_mul,abs_mul]
  exact mul_le_mul_of_nonneg_left (hM x hx i) (abs_nonneg a)

theorem renSlice_occupied {d : ℕ} {δ : ℝ} (hδ : 0 < δ)
    {X : Set (RenScalarSpace d)} (hX : renSliceBounded X) :
    ∃ P : Finset (Fin d → ℤ), ∀ a, a ∈ P ↔ ∃ x∈X, renBSGAddr δ (fun i => x i) = a := by
  obtain ⟨C,hC⟩ := renSliceBounded_cover hδ hX
  exact renBSG_euc_occupied_of_cover hδ X C hC

private theorem renSlice_diff_addr_iff {d : ℕ} (δ : ℝ)
    (A B : Set (RenScalarSpace d)) (a : Fin d → ℤ) :
    (∃ z∈A-B, renBSGAddr δ (fun i => z i) = a) ↔
    (∃ x∈((fun x : RenScalarSpace d => fun i => x i) '' A),
      ∃ y∈((fun x : RenScalarSpace d => fun i => x i) '' B),
      renBSGAddr δ (x-y) = a) := by
  constructor
  · rintro ⟨_,⟨x,hx,y,hy,rfl⟩,h⟩
    exact ⟨_,⟨x,hx,rfl⟩,_,⟨y,hy,rfl⟩,h⟩
  · rintro ⟨_,⟨x,hx,rfl⟩,_,⟨y,hy,rfl⟩,h⟩
    exact ⟨x-y,⟨x,hx,y,hy,rfl⟩,h⟩

private theorem renSlice_addr_iff {d : ℕ} (δ : ℝ)
    (A : Set (RenScalarSpace d)) (a : Fin d → ℤ) :
    (∃ z∈A, renBSGAddr δ (fun i => z i) = a) ↔
    (∃ x∈((fun x : RenScalarSpace d => fun i => x i) '' A), renBSGAddr δ x = a) := by
  constructor
  · rintro ⟨z,hz,h⟩
    exact ⟨_,⟨z,hz,rfl⟩,h⟩
  · rintro ⟨_,⟨x,hx,rfl⟩,h⟩
    exact ⟨x,hx,h⟩

def renSliceRuzsaCost (d : ℕ) : ℝ := ((d+1)^d : ℕ)^2 * (2:ℝ)^(3*d) * ((3:ℕ)^d : ℕ)^2

/-- Actual Euclidean Ruzsa triangle. The occupied sets are constructed,
not parameters in the statement. -/
theorem renSliceRuzsa_triangle {d : ℕ} {δ : ℝ} (hδ : 0 < δ)
    (A B C : Set (RenScalarSpace d))
    (hA : renSliceBounded A) (hB : renSliceBounded B) (hC : renSliceBounded C) :
    (renBSGBallNum δ B : ℝ)*renBSGBallNum δ (A-C) ≤
      renSliceRuzsaCost d * renBSGBallNum δ (A-B) * renBSGBallNum δ (B-C) := by
  obtain ⟨P,hP⟩ := renSlice_occupied hδ hA
  obtain ⟨Q,hQ⟩ := renSlice_occupied hδ hB
  obtain ⟨U,hU⟩ := renSlice_occupied hδ hC
  obtain ⟨S,hS⟩ := renSlice_occupied hδ (renSliceBounded_sub hA hC)
  obtain ⟨T,hT⟩ := renSlice_occupied hδ (renSliceBounded_sub hA hB)
  obtain ⟨V,hV⟩ := renSlice_occupied hδ (renSliceBounded_sub hB hC)
  let e := fun x : RenScalarSpace d => fun i => x i
  have h := renDiscretizedRuzsa_triangle δ (e '' A) (e '' B) (e '' C) P Q U S T V
    (fun a => (hP a).trans (renSlice_addr_iff δ A a))
    (fun a => (hQ a).trans (renSlice_addr_iff δ B a))
    (fun a => (hU a).trans (renSlice_addr_iff δ C a))
    (fun a => (hS a).trans (renSlice_diff_addr_iff δ A C a))
    (fun a => (hT a).trans (renSlice_diff_addr_iff δ A B a))
    (fun a => (hV a).trans (renSlice_diff_addr_iff δ B C a))
  have hq := (renBSG_euc_ball_num_compare hδ B Q hQ).1
  have hs := (renBSG_euc_ball_num_compare hδ (A-C) S hS).1
  have ht := (renBSG_euc_ball_num_compare hδ (A-B) T hT).2
  have hv := (renBSG_euc_ball_num_compare hδ (B-C) V hV).2
  have hh : (Q.card:ℝ)*S.card ≤ (2:ℝ)^(3*d)*T.card*V.card := by exact_mod_cast h
  have hq' : (renBSGBallNum δ B:ℝ) ≤ Q.card*((d+1)^d : ℕ) := by exact_mod_cast hq
  have hs' : (renBSGBallNum δ (A-C):ℝ) ≤ S.card*((d+1)^d : ℕ) := by exact_mod_cast hs
  have ht' : (T.card:ℝ) ≤ renBSGBallNum δ (A-B)*((3:ℕ)^d : ℕ) := by exact_mod_cast ht
  have hv' : (V.card:ℝ) ≤ renBSGBallNum δ (B-C)*((3:ℕ)^d : ℕ) := by exact_mod_cast hv
  calc
    _ ≤ (Q.card*((d+1)^d : ℕ):ℝ)*(S.card*((d+1)^d : ℕ)) :=
      mul_le_mul hq' hs' (by positivity) (by positivity)
    _ = ((d+1)^d : ℕ)^2 * ((Q.card:ℝ)*S.card) := by ring
    _ ≤ ((d+1)^d : ℕ)^2 * ((2:ℝ)^(3*d)*T.card*V.card) :=
      mul_le_mul_of_nonneg_left hh (by positivity)
    _ = ((d+1)^d : ℕ)^2 * (2:ℝ)^(3*d) * ((T.card:ℝ)*V.card) := by ring
    _ ≤ ((d+1)^d : ℕ)^2 * (2:ℝ)^(3*d) *
        ((renBSGBallNum δ (A-B)*((3:ℕ)^d : ℕ):ℝ) *
          (renBSGBallNum δ (B-C)*((3:ℕ)^d : ℕ))) := by
      exact mul_le_mul_of_nonneg_left (mul_le_mul ht' hv' (by positivity) (by positivity)) (by positivity)
    _ = _ := by unfold renSliceRuzsaCost; ring


theorem renSlice_ball_mono {d : ℕ} {δ : ℝ} (hδ : 0 < δ)
    {A B : Set (RenScalarSpace d)} (hB : renSliceBounded B) (h : A ⊆ B) :
    renBSGBallNum δ A ≤ renBSGBallNum δ B := by
  obtain ⟨C,hC,hcard⟩ := renBSGBallNum_attained δ B (renSliceBounded_cover hδ hB)
  rw [← hcard]
  exact renBSGBallNum_le δ A C (fun x hx => hC x (h hx))

theorem renSlice_ball_neg {d : ℕ} {δ : ℝ} (hδ : 0 < δ)
    (A : Set (RenScalarSpace d)) (hA : renSliceBounded A) :
    renBSGBallNum δ (-A) = renBSGBallNum δ A := by
  classical
  have hle (X : Set (RenScalarSpace d)) (hX : renSliceBounded X) :
      renBSGBallNum δ (-X) ≤ renBSGBallNum δ X := by
    obtain ⟨C,hC,hcard⟩ := renBSGBallNum_attained δ X (renSliceBounded_cover hδ hX)
    rw [← hcard]
    apply (renBSGBallNum_le δ (-X) (C.image Neg.neg) ?_).trans card_image_le
    intro x hx
    obtain ⟨c,hc,hd⟩ := hC (-x) (Set.mem_neg.mp hx)
    refine ⟨-c,mem_image.mpr ⟨c,hc,rfl⟩,?_⟩
    rw [← dist_neg_neg x (-c),neg_neg]
    exact hd
  exact le_antisymm (hle A hA) (by simpa using hle (-A) (renSliceBounded_neg hA))

private theorem renSlice_sub_neg {d : ℕ} (A B : Set (RenScalarSpace d)) :
    A - (-B) = A+B := by
  ext z
  constructor
  · rintro ⟨x,hx,y,hy,rfl⟩
    exact ⟨x,hx,-y,Set.mem_neg.mp hy,sub_eq_add_neg _ _ |>.symm⟩
  · rintro ⟨x,hx,y,hy,rfl⟩
    exact ⟨x,hx,-y,Set.mem_neg.mpr (by simpa using hy),by simp⟩

private theorem renSlice_sub_flip {d : ℕ} (A B : Set (RenScalarSpace d)) :
    -(A-B) = B-A := by
  ext z
  constructor
  · intro hz
    obtain ⟨x,hx,y,hy,h⟩ := Set.mem_sub.mp (Set.mem_neg.mp hz)
    exact ⟨y,hy,x,hx,by simpa only [neg_sub,neg_neg] using congrArg Neg.neg h⟩
  · rintro ⟨y,hy,x,hx,rfl⟩
    exact Set.mem_neg.mpr ⟨x,hx,y,hy,(neg_sub _ _).symm⟩

theorem renSlice_ball_sub_flip {d : ℕ} {δ : ℝ} (hδ : 0 < δ)
    (A B : Set (RenScalarSpace d)) (hA : renSliceBounded A) (hB : renSliceBounded B) :
    renBSGBallNum δ (A-B) = renBSGBallNum δ (B-A) := by
  calc
    _ = renBSGBallNum δ (-(A-B)) := (renSlice_ball_neg hδ _ (renSliceBounded_sub hA hB)).symm
    _ = _ := by rw [renSlice_sub_flip]

theorem renSliceRuzsa_sum_triangle {d : ℕ} {δ : ℝ} (hδ : 0 < δ)
    (A B C : Set (RenScalarSpace d)) (hA : renSliceBounded A)
    (hB : renSliceBounded B) (hC : renSliceBounded C) :
    (renBSGBallNum δ C:ℝ)*renBSGBallNum δ (A+B) ≤
      renSliceRuzsaCost d * renBSGBallNum δ (A-C) * renBSGBallNum δ (C+B) := by
  simpa only [renSlice_sub_neg] using renSliceRuzsa_triangle hδ A C (-B)
    hA hC (renSliceBounded_neg hB)

theorem renSliceRuzsa_self_difference {d : ℕ} {δ : ℝ} (hδ : 0 < δ)
    (A B : Set (RenScalarSpace d)) (hA : renSliceBounded A)
    (hB : renSliceBounded B) :
    (renBSGBallNum δ B:ℝ)*renBSGBallNum δ (A-A) ≤
      renSliceRuzsaCost d * (renBSGBallNum δ (A+B):ℝ)^2 := by
  have h := renSliceRuzsa_triangle hδ A (-B) A hA (renSliceBounded_neg hB) hA
  rw [renSlice_ball_neg hδ B hB,renSlice_sub_neg,
    renSlice_ball_sub_flip hδ (-B) A (renSliceBounded_neg hB) hA,renSlice_sub_neg] at h
  convert h using 1 <;> ring

def renSliceDilationCost (d H : ℕ) : ℝ := ((2*(H+1)+7)^d*(d+1)^d : ℕ)

/-- True scalar dilation at the same δ. The output cover is constructed
around the dilated input centers and refined by actual half-open cells. -/
theorem renSlice_ball_dilation {d : ℕ} {δ : ℝ} (hδ : 0 < δ)
    (A : Set (RenScalarSpace d)) (hA : renSliceBounded A)
    (a : ℝ) (H : ℕ) (ha : |a| ≤ H) :
    (renBSGBallNum δ (a • A):ℝ) ≤ renSliceDilationCost d H * renBSGBallNum δ A := by
  classical
  obtain ⟨C,hC,hcard⟩ := renBSGBallNum_attained δ A (renSliceBounded_cover hδ hA)
  let D := C.image (a • ·)
  have hD : renBSGFiniteBallCover δ (↑D : Set (RenScalarSpace d)) D := by
    intro x hx
    exact ⟨x,hx,by simpa using hδ.le⟩
  obtain ⟨F,hF,hFcard⟩ := renScalarPerturb_cover hδ (↑D : Set (RenScalarSpace d)) (a • A) H D hD (by
    rintro _ ⟨x,hx,rfl⟩
    obtain ⟨c,hc,hd⟩ := hC x hx
    refine ⟨a • c,mem_image.mpr ⟨c,hc,rfl⟩,?_⟩
    intro i
    simp only [PiLp.smul_apply,smul_eq_mul]
    rw [← mul_sub,abs_mul]
    exact (mul_le_mul_of_nonneg_left (renBSGEuc_dist_coord x c hd i) (abs_nonneg a)).trans
      (mul_le_mul_of_nonneg_right ha hδ.le))
  have h : renBSGBallNum δ (a • A) ≤ C.card*(2*(H+1)+7)^d*(d+1)^d :=
    (renBSGBallNum_le δ _ F hF).trans (hFcard.trans
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ card_image_le)))
  rw [hcard] at h
  unfold renSliceDilationCost
  exact_mod_cast (show renBSGBallNum δ (a • A) ≤
    ((2*(H+1)+7)^d*(d+1)^d) * renBSGBallNum δ A by convert h using 1 <;> ring)

end
end Falconer
