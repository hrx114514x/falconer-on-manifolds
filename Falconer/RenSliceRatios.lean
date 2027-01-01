import Falconer.RenSliceDoubling

/-! Ren §3.3: ratios of the mixed-sum coefficients are good scalars
for the very same original X, using actual Euclidean ball covers. -/
open Set
open scoped Pointwise
namespace Falconer
noncomputable section

theorem renSlice_smul_sum {d : ℕ} (a : ℝ) (A B : Set (RenScalarSpace d)) :
    a • (A+B) = a • A + a • B := by
  ext z
  constructor
  · rintro ⟨_,⟨x,hx,y,hy,rfl⟩,rfl⟩
    exact ⟨a • x,Set.smul_mem_smul_set hx,a • y,Set.smul_mem_smul_set hy,(smul_add ..).symm⟩
  · rintro ⟨_,⟨x,hx,rfl⟩,_,⟨y,hy,rfl⟩,rfl⟩
    exact ⟨x+y,Set.add_mem_add hx hy,smul_add ..⟩

theorem renSlice_smul_smul {d : ℕ} (a b : ℝ) (A : Set (RenScalarSpace d)) :
    a • (b • A) = (a*b) • A := by
  ext z
  constructor
  · rintro ⟨_,⟨x,hx,rfl⟩,rfl⟩
    exact ⟨x,hx,(smul_smul a b x).symm⟩
  · rintro ⟨x,hx,rfl⟩
    exact ⟨b • x,Set.smul_mem_smul_set hx,smul_smul ..⟩

theorem renSlice_sub_negative {d : ℕ} (A B : Set (RenScalarSpace d)) : A - (-B) = A+B := by
  ext z
  constructor
  · rintro ⟨x,hx,y,hy,rfl⟩
    exact ⟨x,hx,-y,Set.mem_neg.mp hy,(sub_eq_add_neg _ _).symm⟩
  · rintro ⟨x,hx,y,hy,rfl⟩
    exact ⟨x,hx,-y,Set.mem_neg.mpr (by simpa using hy),by simp⟩

private theorem renSlice_negative_sub {d : ℕ} (A B : Set (RenScalarSpace d)) :
    (-A)-B = -(A+B) := by
  ext z
  constructor
  · rintro ⟨x,hx,y,hy,rfl⟩
    exact Set.mem_neg.mpr ⟨-x,Set.mem_neg.mp hx,y,hy,by rw [neg_sub,sub_eq_add_neg,add_comm]⟩
  · intro hz
    obtain ⟨x,hx,y,hy,h⟩ := Set.mem_add.mp (Set.mem_neg.mp hz)
    exact ⟨-x,Set.mem_neg.mpr (by simpa using hx),y,hy,by
      have hh := congrArg Neg.neg h
      simpa only [neg_add_rev,neg_neg,sub_eq_add_neg,add_comm] using hh⟩

/-- The difference version of the normalized ratio estimate in the
proof of §3.3. A second sum is a genuine scalar multiple of the
original mixed sum at the base slice b. -/
theorem renSlice_ratio_difference {d : ℕ} {δ : ℝ} (hδ : 0 < δ)
    (X Y : Set (RenScalarSpace d)) (hX : renSliceBounded X)
    (hY : renSliceBounded Y) (a : ℝ) {b : ℝ} (hb : b ≠ 0)
    (H : ℕ) (ha : |a/b| ≤ H) :
    (renBSGBallNum δ (a • Y):ℝ)*renBSGBallNum δ (X-(a/b) • X) ≤
      renSliceRuzsaCost d * renSliceDilationCost d H *
        renBSGBallNum δ (X+a • Y) * renBSGBallNum δ (X+b • Y) := by
  let q := a/b
  have hq : q*b=a := div_mul_cancel₀ a hb
  have h := renSliceRuzsa_triangle hδ X (-(a • Y)) (q • X) hX
    (renSliceBounded_neg (renSliceBounded_smul hY a)) (renSliceBounded_smul hX q)
  rw [renSlice_ball_neg hδ _ (renSliceBounded_smul hY a),renSlice_sub_negative,
    renSlice_negative_sub,
    renSlice_ball_neg hδ _ (renSliceBounded_add (renSliceBounded_smul hY a) (renSliceBounded_smul hX q)),
    add_comm (a • Y) (q • X)] at h
  have hd := renSlice_ball_dilation hδ (X+b • Y)
    (renSliceBounded_add hX (renSliceBounded_smul hY b)) q H ha
  rw [renSlice_smul_sum,renSlice_smul_smul,hq] at hd
  calc
    _ ≤ _ := h
    _ ≤ renSliceRuzsaCost d * renBSGBallNum δ (X+a • Y) *
      (renSliceDilationCost d H * renBSGBallNum δ (X+b • Y)) :=
      mul_le_mul_of_nonneg_left hd (by have := renSliceCost_nonneg d; positivity)
    _ = _ := by ring

/-- A self-sum and a ratio-difference control the sum version actually
needed by the scalar-ring closure. -/
theorem renSlice_ratio_sum_from_difference {d : ℕ} {δ : ℝ} (hδ : 0 < δ)
    (X : Set (RenScalarSpace d)) (hX : renSliceBounded X) (q : ℝ) :
    (renBSGBallNum δ X:ℝ)*renBSGBallNum δ (X+q • X) ≤
      renSliceRuzsaCost d * renBSGBallNum δ (X+X) * renBSGBallNum δ (X-q • X) := by
  have h := renSliceRuzsa_sum_triangle hδ X (q • X) (-X) hX
    (renSliceBounded_smul hX q) (renSliceBounded_neg hX)
  have he : (-X)+q • X = q • X-X := by
    rw [add_comm,← renSlice_sub_negative,neg_neg]
  rw [renSlice_ball_neg hδ X hX,renSlice_sub_negative,he,
    renSlice_ball_sub_flip hδ (q • X) X (renSliceBounded_smul hX q) hX] at h
  exact h


private theorem renSlice_ratio_pay {p q U L : ℝ}
    (hL : 0 < L) (hp : L ≤ p) (hq : 0 ≤ q) (h : p*q ≤ U) : q ≤ U/L := by
  apply (le_div_iff₀ hL).mpr
  calc
    q*L ≤ q*p := mul_le_mul_of_nonneg_left hp hq
    _ ≤ U := by simpa only [mul_comm q p] using h

/-- Explicit quantitative initialization of the scalar-ring argument
from two original mixed-sum covers. The budget assumptions directly
state sufficient bounds and contain no sum-product growth hypothesis. -/
theorem renSlice_ratio_good {d : ℕ} {δ L U K : ℝ} (hδ : 0 < δ)
    (hL : 0 < L) (hK : 1 ≤ K)
    (X Y : Set (RenScalarSpace d)) (hX : renSliceBounded X)
    (hY : renSliceBounded Y) (hYn : Y.Nonempty)
    (a : ℝ) {b : ℝ} (hb : b ≠ 0)
    (H : ℕ) (ha : |a/b| ≤ H) (hHK : (H:ℝ) ≤ K)
    (hx : L ≤ renBSGBallNum δ X)
    (hay : L ≤ renBSGBallNum δ (a • Y))
    (hby : L ≤ renBSGBallNum δ (b • Y))
    (hsa : (renBSGBallNum δ (X+a • Y):ℝ) ≤ U)
    (hsb : (renBSGBallNum δ (X+b • Y):ℝ) ≤ U)
    (hKdouble : renSliceRuzsaCost d * U^2 ≤ K*L^2)
    (hKratio : renSliceRuzsaCost d^3 * renSliceDilationCost d H * U^4 ≤ K*L^4) :
    renScalarGood δ X K 1 ∧ renScalarGood δ X K (a/b) := by
  let D := renSliceRuzsaCost d
  let E := renSliceDilationCost d H
  have hD : 0 ≤ D := renSliceCost_nonneg d
  have hE : 0 ≤ E := renSliceDilationCost_nonneg d H
  have hU : 0 ≤ U := (by positivity : (0:ℝ) ≤ renBSGBallNum δ (X+b • Y)).trans hsb
  have hK' : 0 ≤ K := zero_le_one.trans hK
  have hbyN : (b • Y).Nonempty := by
    obtain ⟨y,hy⟩ := hYn
    exact ⟨b • y,Set.smul_mem_smul_set hy⟩
  have hxx : (renBSGBallNum δ (X+X):ℝ) ≤ D*U^2/L := by
    apply renSlice_ratio_pay hL hby (by positivity)
    exact (renSlice_mixed_doubling hδ X (b • Y) hX (renSliceBounded_smul hY b) hbyN).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hsb 2) hD)
  have hdiff : (renBSGBallNum δ (X-(a/b) • X):ℝ) ≤ D*E*U^2/L := by
    apply renSlice_ratio_pay hL hay (by positivity)
    calc
      _ ≤ _ := renSlice_ratio_difference hδ X Y hX hY a hb H ha
      _ = D*E*((renBSGBallNum δ (X+a • Y):ℝ)*renBSGBallNum δ (X+b • Y)) := by dsimp [D,E]; ring
      _ ≤ D*E*(U*U) := mul_le_mul_of_nonneg_left (mul_le_mul hsa hsb (by positivity) hU) (by positivity)
      _ = _ := by ring
  have hsum : (renBSGBallNum δ (X+(a/b) • X):ℝ) ≤ D^3*E*U^4/L^3 := by
    have h := renSlice_ratio_sum_from_difference hδ X hX (a/b)
    have h' : (renBSGBallNum δ (X+(a/b) • X):ℝ) ≤ D*(D*U^2/L)*(D*E*U^2/L)/L := by
      apply renSlice_ratio_pay hL hx (by positivity)
      exact h.trans (mul_le_mul (mul_le_mul_of_nonneg_left hxx hD) hdiff (by positivity) (by positivity))
    exact h'.trans_eq (by field_simp [hL.ne']; ring)
  have hb1 : D*U^2/L ≤ K*L := by
    apply (div_le_iff₀ hL).mpr
    convert hKdouble using 1 <;> ring
  have hb2 : D^3*E*U^4/L^3 ≤ K*L := by
    apply (div_le_iff₀ (by positivity : 0 < L^3)).mpr
    convert hKratio using 1 <;> ring
  have he : (1:ℝ) • X = X := by
    ext x
    simp
  refine ⟨⟨by simpa using hK,?_⟩,⟨ha.trans hHK,?_⟩⟩
  · rw [he]
    exact hxx.trans (hb1.trans (mul_le_mul_of_nonneg_left hx hK'))
  · exact hsum.trans (hb2.trans (mul_le_mul_of_nonneg_left hx hK'))

end
end Falconer
