import Falconer.RenSliceOverlap

/-! Ren §3.4 Claim 2: uniform small sums for one fixed pair of slice sets
from small sums at each slice and large thick overlaps. This is the
arithmetic transfer, not the separate measure/Fubini overlap selection
or Theorem 3.6 gain. -/
open Set Finset
open scoped Pointwise
namespace Falconer
noncomputable section

theorem renSliceCost_nonneg (d : ℕ) : 0 ≤ renSliceRuzsaCost d := by
  unfold renSliceRuzsaCost
  positivity

theorem renSliceDilationCost_nonneg (d H : ℕ) : 0 ≤ renSliceDilationCost d H := by
  unfold renSliceDilationCost
  positivity

private theorem renSlice_div_pay {p q U L : ℝ}
    (hL : 0 < L) (hp : L ≤ p) (hq : 0 ≤ q) (h : p*q ≤ U) : q ≤ U/L := by
  apply (le_div_iff₀ hL).mpr
  calc
    q*L ≤ q*p := mul_le_mul_of_nonneg_left hp hq
    _ ≤ U := by simpa only [mul_comm q p] using h

/-- Two Ruzsa triangle steps transfer a small sum to a different pair,
with no assumptions on how the two pairs were chosen. -/
theorem renSlice_transfer_product {d : ℕ} {δ : ℝ} (hδ : 0 < δ)
    (X₀ X₁ Y₀ Y₁ : Set (RenScalarSpace d))
    (hX₀ : renSliceBounded X₀) (hX₁ : renSliceBounded X₁)
    (hY₀ : renSliceBounded Y₀) (hY₁ : renSliceBounded Y₁) :
    (renBSGBallNum δ X₁:ℝ)*renBSGBallNum δ Y₁*renBSGBallNum δ (X₀+Y₀) ≤
      renSliceRuzsaCost d ^ 2 * renBSGBallNum δ (X₀-X₁) *
        renBSGBallNum δ (Y₁-Y₀) * renBSGBallNum δ (X₁+Y₁) := by
  have h₁ := renSliceRuzsa_sum_triangle hδ X₀ Y₀ X₁ hX₀ hY₀ hX₁
  have h₂ := renSliceRuzsa_sum_triangle hδ Y₀ X₁ Y₁ hY₀ hX₁ hY₁
  rw [add_comm Y₀ X₁,add_comm Y₁ X₁,renSlice_ball_sub_flip hδ Y₀ Y₁ hY₀ hY₁] at h₂
  have hD := renSliceCost_nonneg d
  calc
    _ = (renBSGBallNum δ Y₁:ℝ)*
      ((renBSGBallNum δ X₁:ℝ)*renBSGBallNum δ (X₀+Y₀)) := by ring
    _ ≤ (renBSGBallNum δ Y₁:ℝ)*
      (renSliceRuzsaCost d * renBSGBallNum δ (X₀-X₁) * renBSGBallNum δ (X₁+Y₀)) :=
      mul_le_mul_of_nonneg_left h₁ (by positivity)
    _ = renSliceRuzsaCost d * renBSGBallNum δ (X₀-X₁) *
      ((renBSGBallNum δ Y₁:ℝ)*renBSGBallNum δ (X₁+Y₀)) := by ring
    _ ≤ renSliceRuzsaCost d * renBSGBallNum δ (X₀-X₁) *
      (renSliceRuzsaCost d * renBSGBallNum δ (Y₁-Y₀) * renBSGBallNum δ (X₁+Y₁)) :=
      mul_le_mul_of_nonneg_left h₂ (by positivity)
    _ = _ := by ring

/-- A common reference pair X₀,Y₀ inherits every slice's small-sum
bound when thick overlaps are large and the affine coefficients and
their inverses are controlled. L bounds all relevant side/anchor
covering counts below; U bounds both initial mixed sums above. -/
theorem renSlice_claim2 {d : ℕ} {δ L U : ℝ} (hδ : 0 < δ)
    (hL : 0 < L) (hU : 0 ≤ U) (H J : ℕ)
    (X₀ X₁ Y₀ Y₁ Zx Zy : Set (RenScalarSpace d))
    (hX₀ : renSliceBounded X₀) (hX₁ : renSliceBounded X₁)
    (hY₀ : renSliceBounded Y₀) (hY₁ : renSliceBounded Y₁)
    (hZx₀ : renSliceNear δ J X₀ Zx) (hZx₁ : renSliceNear δ J X₁ Zx)
    (hZy₀ : renSliceNear δ J Y₀ Zy) (hZy₁ : renSliceNear δ J Y₁ Zy)
    (a₀ a₁ : ℝ) (ha₀ : a₀ ≠ 0) (ha₁ : a₁ ≠ 0)
    (ha₁b : |a₁| ≤ H) (hai₀ : |a₀⁻¹| ≤ H) (hai₁ : |a₁⁻¹| ≤ H)
    (hx₀ : L ≤ renBSGBallNum δ X₀) (hx₁ : L ≤ renBSGBallNum δ X₁)
    (hay₀ : L ≤ renBSGBallNum δ (a₀ • Y₀))
    (hay₁ : L ≤ renBSGBallNum δ (a₁ • Y₁))
    (hzx : L ≤ renBSGBallNum δ Zx) (hzy : L ≤ renBSGBallNum δ Zy)
    (hs₀ : (renBSGBallNum δ (X₀+a₀ • Y₀):ℝ) ≤ U)
    (hs₁ : (renBSGBallNum δ (X₁+a₁ • Y₁):ℝ) ≤ U) :
    (renBSGBallNum δ (X₀+a₁ • Y₀):ℝ) ≤
      renSliceRuzsaCost d^8 * renSliceDilationCost d H^3 *
        renSliceDilationCost d J^4 * U^9 / L^8 := by
  let D := renSliceRuzsaCost d
  let E := renSliceDilationCost d H
  let F := renSliceDilationCost d J
  have hD : 0 ≤ D := renSliceCost_nonneg d
  have hE : 0 ≤ E := renSliceDilationCost_nonneg d H
  have hF : 0 ≤ F := renSliceDilationCost_nonneg d J
  let Bx := D*U^2/L
  let By := E*D*U^2/L
  let Cx := D*F^2 * Bx * Bx / L
  let Cy := D*F^2 * By * By / L
  have hBx : 0 ≤ Bx := by dsimp [Bx]; positivity
  have hBy : 0 ≤ By := by dsimp [By]; positivity
  have hCx : 0 ≤ Cx := by dsimp [Cx]; positivity
  have hCy : 0 ≤ Cy := by dsimp [Cy]; positivity
  have hxx (X Y : Set (RenScalarSpace d)) (hX : renSliceBounded X)
      (hY : renSliceBounded Y) (a : ℝ) (hay : L ≤ renBSGBallNum δ (a • Y))
      (hs : (renBSGBallNum δ (X+a • Y):ℝ) ≤ U) :
      (renBSGBallNum δ (X-X):ℝ) ≤ Bx := by
    have h := renSliceRuzsa_self_difference hδ X (a • Y) hX (renSliceBounded_smul hY a)
    apply renSlice_div_pay hL hay (by positivity)
    exact h.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hs 2) hD)
  have hyy (X Y : Set (RenScalarSpace d)) (hX : renSliceBounded X)
      (hY : renSliceBounded Y) (a : ℝ) (ha : a ≠ 0) (hai : |a⁻¹| ≤ H)
      (hx : L ≤ renBSGBallNum δ X)
      (hs : (renBSGBallNum δ (X+a • Y):ℝ) ≤ U) :
      (renBSGBallNum δ (Y-Y):ℝ) ≤ By := by
    have h := renSliceRuzsa_scaled_self_difference hδ X Y hX hY ha H hai
    apply renSlice_div_pay hL hx (by positivity)
    exact h.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hs 2) (by positivity))
  have hxx₀ := hxx X₀ Y₀ hX₀ hY₀ a₀ hay₀ hs₀
  have hxx₁ := hxx X₁ Y₁ hX₁ hY₁ a₁ hay₁ hs₁
  have hyy₀ := hyy X₀ Y₀ hX₀ hY₀ a₀ ha₀ hai₀ hx₀ hs₀
  have hyy₁ := hyy X₁ Y₁ hX₁ hY₁ a₁ ha₁ hai₁ hx₁ hs₁
  have hcross (A B Z : Set (RenScalarSpace d))
      (hA : renSliceBounded A) (hB : renSliceBounded B)
      (hAZ : renSliceNear δ J A Z) (hBZ : renSliceNear δ J B Z)
      (hz : L ≤ renBSGBallNum δ Z) (M : ℝ) (hM : 0 ≤ M)
      (ha : (renBSGBallNum δ (A-A):ℝ) ≤ M)
      (hb : (renBSGBallNum δ (B-B):ℝ) ≤ M) :
      (renBSGBallNum δ (A-B):ℝ) ≤ D*F^2*M*M/L := by
    have h := renSlice_overlap_difference hδ J A B Z hA hB hAZ hBZ
    apply renSlice_div_pay hL hz (by positivity)
    calc
      _ ≤ _ := h
      _ = D*F^2*((renBSGBallNum δ (A-A):ℝ)*renBSGBallNum δ (B-B)) := by dsimp [D,F]; ring
      _ ≤ D*F^2*(M*M) := mul_le_mul_of_nonneg_left
        (mul_le_mul ha hb (by positivity) hM) (by positivity)
      _ = _ := by ring
  have hcrossX : (renBSGBallNum δ (X₀-X₁):ℝ) ≤ Cx :=
    hcross X₀ X₁ Zx hX₀ hX₁ hZx₀ hZx₁ hzx Bx hBx hxx₀ hxx₁
  have hcrossY : (renBSGBallNum δ (Y₁-Y₀):ℝ) ≤ Cy :=
    hcross Y₁ Y₀ Zy hY₁ hY₀ hZy₁ hZy₀ hzy By hBy hyy₁ hyy₀
  have hscaleY := renSlice_ball_dilation hδ (Y₁-Y₀) (renSliceBounded_sub hY₁ hY₀) a₁ H ha₁b
  rw [renSlice_smul_difference] at hscaleY
  have hscaleY' : (renBSGBallNum δ (a₁ • Y₁-a₁ • Y₀):ℝ) ≤ E*Cy :=
    hscaleY.trans (mul_le_mul_of_nonneg_left hcrossY hE)
  have hprod := renSlice_transfer_product hδ X₀ X₁ (a₁ • Y₀) (a₁ • Y₁)
    hX₀ hX₁ (renSliceBounded_smul hY₀ a₁) (renSliceBounded_smul hY₁ a₁)
  have hside : L^2 ≤ (renBSGBallNum δ X₁:ℝ)*renBSGBallNum δ (a₁ • Y₁) := by
    rw [pow_two]
    exact mul_le_mul hx₁ hay₁ hL.le (by positivity)
  have hout : (renBSGBallNum δ (X₀+a₁ • Y₀):ℝ) ≤ D^2*Cx*(E*Cy)*U/L^2 := by
    apply renSlice_div_pay (by positivity : 0 < L^2) hside (by positivity)
    calc
      _ ≤ _ := hprod
      _ ≤ D^2*Cx*(E*Cy)*U := by
        exact mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hcrossX (by positivity))
          hscaleY' (by positivity) (by positivity)) hs₁ (by positivity) (by positivity)
  calc
    _ ≤ _ := hout
    _ = _ := by
      dsimp [Cx,Cy,Bx,By,D,E,F]
      field_simp [hL.ne']
      <;> ring

end
end Falconer
