import Falconer.RenSliceRuzsa

/-! Thick overlaps and uniform difference transfer, as in the proof
of Ren Theorem 3.7 Claim 2. A shared anchor can consist of true thickened
points, not just points in a literal intersection. -/
open Set Finset
open scoped Pointwise
namespace Falconer
noncomputable section

def renSliceNear {d : ℕ} (δ : ℝ) (H : ℕ)
    (A Z : Set (RenScalarSpace d)) : Prop :=
  ∀ z∈Z, ∃ x∈A, ∀ i, |z i-x i| ≤ (H:ℝ)*δ

theorem renSliceNear_bounded {d : ℕ} {δ : ℝ} {H : ℕ}
    {A Z : Set (RenScalarSpace d)} (hA : renSliceBounded A) (hAZ : renSliceNear δ H A Z) :
    renSliceBounded Z := by
  obtain ⟨M,hM⟩ := hA
  refine ⟨M+(H:ℝ)*δ,?_⟩
  intro z hz i
  obtain ⟨x,hx,hzx⟩ := hAZ z hz
  calc
    |z i| = |(z i-x i)+x i| := by ring_nf
    _ ≤ |z i-x i|+|x i| := abs_add_le _ _
    _ ≤ _ := by linarith [hzx i,hM x hx i]

/-- Any difference of an original point with an anchor point is
within Hδ coordinatewise of an actual original self-difference. -/
theorem renSlice_near_difference {d : ℕ} {δ : ℝ} (hδ : 0 < δ)
    (H : ℕ) (A Z : Set (RenScalarSpace d)) (hA : renSliceBounded A)
    (hAZ : renSliceNear δ H A Z) :
    (renBSGBallNum δ (A-Z):ℝ) ≤ renSliceDilationCost d H * renBSGBallNum δ (A-A) := by
  obtain ⟨C,hC,hcard⟩ := renBSGBallNum_attained δ (A-A)
    (renSliceBounded_cover hδ (renSliceBounded_sub hA hA))
  obtain ⟨F,hF,hFc⟩ := renScalarPerturb_cover hδ (A-A) (A-Z) H C hC (by
    rintro _ ⟨x,hx,z,hz,rfl⟩
    obtain ⟨u,hu,hzu⟩ := hAZ z hz
    refine ⟨x-u,Set.sub_mem_sub hx hu,?_⟩
    intro i
    simp only [PiLp.sub_apply]
    rw [show x i-z i-(x i-u i) = -(z i-u i) by ring,abs_neg]
    exact hzu i)
  have h := (renBSGBallNum_le δ (A-Z) F hF).trans hFc
  rw [hcard] at h
  unfold renSliceDilationCost
  exact_mod_cast (show renBSGBallNum δ (A-Z) ≤
    (2*(H+1)+7)^d*(d+1)^d * renBSGBallNum δ (A-A) by convert h using 1 <;> ring)

/-- Actual large thick overlap gives difference transport. -/
theorem renSlice_overlap_difference {d : ℕ} {δ : ℝ} (hδ : 0 < δ)
    (H : ℕ) (A B Z : Set (RenScalarSpace d))
    (hA : renSliceBounded A) (hB : renSliceBounded B)
    (hAZ : renSliceNear δ H A Z) (hBZ : renSliceNear δ H B Z) :
    (renBSGBallNum δ Z:ℝ)*renBSGBallNum δ (A-B) ≤
      renSliceRuzsaCost d * (renSliceDilationCost d H)^2 *
        renBSGBallNum δ (A-A) * renBSGBallNum δ (B-B) := by
  have hZ := renSliceNear_bounded hA hAZ
  have h := renSliceRuzsa_triangle hδ A Z B hA hZ hB
  rw [renSlice_ball_sub_flip hδ Z B hZ hB] at h
  have h₁ := renSlice_near_difference hδ H A Z hA hAZ
  have h₂ := renSlice_near_difference hδ H B Z hB hBZ
  calc
    _ ≤ _ := h
    _ = renSliceRuzsaCost d * ((renBSGBallNum δ (A-Z):ℝ)*renBSGBallNum δ (B-Z)) := by ring
    _ ≤ renSliceRuzsaCost d *
      ((renSliceDilationCost d H * renBSGBallNum δ (A-A)) *
        (renSliceDilationCost d H * renBSGBallNum δ (B-B))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul h₁ h₂ (by positivity)
        (by unfold renSliceDilationCost; positivity)) (by unfold renSliceRuzsaCost; positivity)
    _ = _ := by ring

theorem renSlice_smul_difference {d : ℕ} (a : ℝ) (A B : Set (RenScalarSpace d)) :
    a • (A-B) = a • A - a • B := by
  ext z
  constructor
  · rintro ⟨_,⟨x,hx,y,hy,rfl⟩,rfl⟩
    exact ⟨a • x,Set.smul_mem_smul_set hx,a • y,Set.smul_mem_smul_set hy,(smul_sub ..).symm⟩
  · rintro ⟨_,⟨x,hx,rfl⟩,_,⟨y,hy,rfl⟩,rfl⟩
    exact ⟨x-y,Set.sub_mem_sub hx hy,smul_sub ..⟩

theorem renSlice_smul_inverse {d : ℕ} {a : ℝ} (ha : a ≠ 0)
    (A : Set (RenScalarSpace d)) : a⁻¹ • (a • A) = A := by
  ext z
  constructor
  · rintro ⟨_,⟨x,hx,rfl⟩,rfl⟩
    simpa [smul_smul,ha] using hx
  · intro hz
    exact ⟨a • z,Set.smul_mem_smul_set hz,by simp [smul_smul,ha]⟩

/-- A bound on X+aY controls the unscaled Y self-difference if the
inverse scalar is bounded. -/
theorem renSliceRuzsa_scaled_self_difference {d : ℕ} {δ : ℝ} (hδ : 0 < δ)
    (X Y : Set (RenScalarSpace d)) (hX : renSliceBounded X)
    (hY : renSliceBounded Y) {a : ℝ} (ha : a ≠ 0)
    (H : ℕ) (hInv : |a⁻¹| ≤ H) :
    (renBSGBallNum δ X:ℝ)*renBSGBallNum δ (Y-Y) ≤
      renSliceDilationCost d H * renSliceRuzsaCost d * (renBSGBallNum δ (X+a • Y):ℝ)^2 := by
  have h := renSliceRuzsa_self_difference hδ (a • Y) X
    (renSliceBounded_smul hY a) hX
  rw [add_comm (a • Y) X] at h
  have hd := renSlice_ball_dilation hδ (a • Y - a • Y)
    (renSliceBounded_sub (renSliceBounded_smul hY a) (renSliceBounded_smul hY a)) a⁻¹ H hInv
  rw [← renSlice_smul_difference,renSlice_smul_inverse ha] at hd
  rw [renSlice_smul_difference] at hd
  calc
    _ ≤ (renBSGBallNum δ X:ℝ)*(renSliceDilationCost d H * renBSGBallNum δ (a • Y-a • Y)) :=
      mul_le_mul_of_nonneg_left hd (by positivity)
    _ = renSliceDilationCost d H * ((renBSGBallNum δ X:ℝ)*renBSGBallNum δ (a • Y-a • Y)) := by ring
    _ ≤ renSliceDilationCost d H * (renSliceRuzsaCost d * (renBSGBallNum δ (X+a • Y):ℝ)^2) :=
      mul_le_mul_of_nonneg_left h (by unfold renSliceDilationCost; positivity)
    _ = _ := by ring

end
end Falconer
