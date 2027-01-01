import Mathlib.Analysis.Normed.Group.Constructions
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.Finset.Max
import Mathlib.Tactic

/-! Straight-line graph chart geometry and dyadic parameter rounding.
The coordinates use the max norm; Euclidean tube bounds imply the
coordinate errors individually. -/
namespace Falconer

noncomputable section

variable {d : ℕ}

def renGraphSlope (w : Fin d → ℝ) (k : Fin d) : Fin d → ℝ :=
  fun j => w j/w k

def renGraphIntercept (a w : Fin d → ℝ) (k : Fin d) : Fin d → ℝ :=
  fun j => a j - renGraphSlope w k j*a k

/-- Every nonzero direction has a nonzero dominant coordinate, and all
graph slopes have modulus at most one. -/
theorem ren_dominant_chart (w : Fin d → ℝ) (hw : w ≠ 0) :
    ∃ k : Fin d, w k ≠ 0 ∧ (∀ j, |w j| ≤ |w k|) ∧
      renGraphSlope w k k = 1 ∧ ∀ j, |renGraphSlope w k j| ≤ 1 := by
  have hne : ∃ j, w j ≠ 0 := by
    by_contra! h
    exact hw (funext h)
  obtain ⟨j,hj⟩ := hne
  obtain ⟨k,_,hk⟩ := Finset.exists_max_image Finset.univ
    (fun i : Fin d => |w i|) ⟨j,Finset.mem_univ _⟩
  have hs : ∀ i, |w i| ≤ |w k| := fun i => hk i (Finset.mem_univ _)
  have hpos : 0 < |w k| := (abs_pos.mpr hj).trans_le (hs j)
  have hnon : w k ≠ 0 := abs_pos.mp hpos
  refine ⟨k,hnon,hs,by simp [renGraphSlope,hnon],?_⟩
  intro i
  rw [renGraphSlope,abs_div,div_le_iff₀ hpos,one_mul]
  exact hs i

/-- Every point on the line is exactly on its dominant-coordinate graph. -/
theorem ren_graph_line (a w : Fin d → ℝ) (k : Fin d) (hk : w k ≠ 0)
    (t : ℝ) (j : Fin d) :
    a j+t*w j = renGraphSlope w k j*(a k+t*w k)+renGraphIntercept a w k j := by
  simp only [renGraphSlope,renGraphIntercept]
  field_simp
  <;> ring

/-- A tube of coordinate thickness e around the line lies inside the
graph strip of thickness 2e, evaluated at the actual point coordinate. -/
theorem ren_graph_strip (a w x : Fin d → ℝ) (k : Fin d) (hk : w k ≠ 0)
    (hs : ∀ j, |renGraphSlope w k j| ≤ 1)
    {e : ℝ} (he : 0 ≤ e) (t : ℝ)
    (hclose : ∀ j, |x j-(a j+t*w j)| ≤ e) (j : Fin d) :
    |x j-(renGraphSlope w k j*x k+renGraphIntercept a w k j)| ≤ 2*e := by
  have hlin := ren_graph_line a w k hk t j
  have hid : x j-(renGraphSlope w k j*x k+renGraphIntercept a w k j) =
      (x j-(a j+t*w j)) -
        renGraphSlope w k j*(x k-(a k+t*w k)) := by linarith
  rw [hid]
  calc
    _ ≤ |x j-(a j+t*w j)| +
          |renGraphSlope w k j*(x k-(a k+t*w k))| := abs_sub _ _
    _ ≤ e + 1*e := by
      rw [abs_mul]
      exact add_le_add (hclose j) (mul_le_mul (hs j) (hclose k) (abs_nonneg _) zero_le_one)
    _ = 2*e := by ring

/-- Round a scalar to the lower endpoint of a mesh interval. -/
def renTubeMesh (δ x : ℝ) : ℝ := δ * (⌊x/δ⌋ : ℤ)

theorem ren_tube_mesh_error {δ : ℝ} (hδ : 0 < δ) (x : ℝ) :
    renTubeMesh δ x ≤ x ∧ x < renTubeMesh δ x+δ ∧ |renTubeMesh δ x-x| ≤ δ := by
  have h1 := Int.floor_le (x/δ)
  have h2 := Int.lt_floor_add_one (x/δ)
  have h3 := (le_div_iff₀ hδ).mp h1
  have h4 := (div_lt_iff₀ hδ).mp h2
  dsimp [renTubeMesh]
  rw [add_mul,one_mul] at h4
  refine ⟨by linarith,by linarith,abs_le.mpr ⟨by linarith,by linarith⟩⟩

def renRoundedSlope (δ : ℝ) (w : Fin d → ℝ) (k : Fin d) : Fin d → ℝ :=
  fun j => if j=k then 1 else renTubeMesh δ (renGraphSlope w k j)

def renRoundedIntercept (δ : ℝ) (a w : Fin d → ℝ) (k : Fin d) : Fin d → ℝ :=
  fun j => if j=k then 0 else renTubeMesh δ (renGraphIntercept a w k j)

theorem ren_rounded_slope_error {δ : ℝ} (hδ : 0 < δ)
    (w : Fin d → ℝ) (k : Fin d) (hk : w k ≠ 0) (j : Fin d) :
    |renRoundedSlope δ w k j-renGraphSlope w k j| ≤ δ := by
  by_cases h : j=k
  · subst j
    simp [renRoundedSlope,renGraphSlope,hk,hδ.le]
  · simpa [renRoundedSlope,h] using (ren_tube_mesh_error hδ (renGraphSlope w k j)).2.2

theorem ren_rounded_intercept_error {δ : ℝ} (hδ : 0 < δ)
    (a w : Fin d → ℝ) (k : Fin d) (hk : w k ≠ 0) (j : Fin d) :
    |renRoundedIntercept δ a w k j-renGraphIntercept a w k j| ≤ δ := by
  by_cases h : j=k
  · subst j
    simp [renRoundedIntercept,renGraphIntercept,renGraphSlope,hk,hδ.le]
  · simpa [renRoundedIntercept,h] using
      (ren_tube_mesh_error hδ (renGraphIntercept a w k j)).2.2

/-- Actual containment of every witness point in the rounded graph tube,
with width 2e+2δ in the unit box.  The fixed enlargement is independent
of the dimension and does not depend on the line anchor. -/
theorem ren_rounded_tube_containment {δ e : ℝ} (hδ : 0 < δ) (he : 0 ≤ e)
    (a w x : Fin d → ℝ) (k : Fin d) (hk : w k ≠ 0)
    (hs : ∀ j, |renGraphSlope w k j| ≤ 1)
    (hx : |x k| ≤ 1) (t : ℝ)
    (hclose : ∀ j, |x j-(a j+t*w j)| ≤ e) :
    ∀ j, |x j-(renRoundedSlope δ w k j*x k+renRoundedIntercept δ a w k j)| ≤
      2*e+2*δ := by
  intro j
  have hid : x j-(renRoundedSlope δ w k j*x k+renRoundedIntercept δ a w k j) =
      (x j-(renGraphSlope w k j*x k+renGraphIntercept a w k j)) -
      ((renRoundedSlope δ w k j-renGraphSlope w k j)*x k+
        (renRoundedIntercept δ a w k j-renGraphIntercept a w k j)) := by ring
  rw [hid]
  refine (abs_sub _ _).trans ?_
  have hm : |(renRoundedSlope δ w k j-renGraphSlope w k j)*x k| ≤ δ := by
    rw [abs_mul]
    exact (mul_le_mul (ren_rounded_slope_error hδ w k hk j) hx (abs_nonneg _) hδ.le).trans_eq (mul_one _)
  have hi := ren_rounded_intercept_error hδ a w k hk j
  have hplus := (abs_add_le _ _).trans (add_le_add hm hi)
  linarith [ren_graph_strip a w x k hk hs he t hclose j]

/-- In the actual coordinate max norm the unrounded slope vector has
unit norm. -/
theorem ren_graph_slope_norm (w : Fin d → ℝ) (k : Fin d)
    (hk : w k ≠ 0) (hs : ∀ j, |renGraphSlope w k j| ≤ 1) :
    ‖renGraphSlope w k‖ = 1 := by
  apply le_antisymm
  · exact (pi_norm_le_iff_of_nonneg zero_le_one).mpr (by simpa [Real.norm_eq_abs] using hs)
  · have h := norm_le_pi_norm (renGraphSlope w k) k
    simpa [renGraphSlope,hk] using h

theorem ren_rounded_slope_norm_error {δ : ℝ} (hδ : 0 < δ)
    (w : Fin d → ℝ) (k : Fin d) (hk : w k ≠ 0) :
    ‖renRoundedSlope δ w k-renGraphSlope w k‖ ≤ δ := by
  exact (pi_norm_le_iff_of_nonneg hδ.le).mpr
    (fun j => by simpa [Real.norm_eq_abs] using ren_rounded_slope_error hδ w k hk j)

/-- Normalizing vectors whose first (graph) coordinate is one costs at
most a factor two in max-norm slope comparison. -/
theorem ren_normalized_slope_error {δ : ℝ} (hδ : 0 < δ)
    (w : Fin d → ℝ) (k : Fin d) (hk : w k ≠ 0)
    (hs : ∀ j, |renGraphSlope w k j| ≤ 1) :
    ‖(‖renRoundedSlope δ w k‖)⁻¹ • renRoundedSlope δ w k - renGraphSlope w k‖ ≤ 2*δ := by
  let v := renRoundedSlope δ w k
  let u := renGraphSlope w k
  have hv : 1 ≤ ‖v‖ := by
    have h := norm_le_pi_norm v k
    simpa [v,renRoundedSlope] using h
  have hp : 0 < ‖v‖ := by linarith
  have hu : ‖u‖ = 1 := ren_graph_slope_norm w k hk hs
  have hd : ‖v-u‖ ≤ δ := ren_rounded_slope_norm_error hδ w k hk
  have hvu : ‖v‖ ≤ 1+δ := by
    have h := norm_add_le (v-u) u
    rw [sub_add_cancel,hu] at h
    linarith
  have hsame : (‖v‖)⁻¹ • v - v = ((‖v‖)⁻¹-1) • v := by rw [sub_smul,one_smul]
  have hex : ‖(‖v‖)⁻¹ • v - v‖ = ‖v‖-1 := by
    rw [hsame,norm_smul,Real.norm_eq_abs,abs_of_nonpos]
    · field_simp
    · have h := (inv_le_one₀ hp).mpr hv; linarith
  have ht := norm_add_le ((‖v‖)⁻¹ • v-v) (v-u)
  rw [show (‖v‖)⁻¹ • v-v+(v-u) = (‖v‖)⁻¹ • v-u by abel,hex] at ht
  change ‖(‖v‖)⁻¹ • v-u‖ ≤ 2*δ
  linarith

/-- Dominant graph normalization chooses one of the two orientations of
the original direction.  This is the actual signed slope comparison,
not a presumed matching orientation. -/
theorem ren_graph_slope_orientation (w : Fin d → ℝ) (k : Fin d)
    (hk : w k ≠ 0) (hs : ∀ j, |renGraphSlope w k j| ≤ 1) :
    renGraphSlope w k = (‖w‖)⁻¹ • w ∨
      renGraphSlope w k = -((‖w‖)⁻¹ • w) := by
  have hscale : renGraphSlope w k = (w k)⁻¹ • w := by
    funext j
    simp [renGraphSlope,div_eq_mul_inv,mul_comm]
  have hu := ren_graph_slope_norm w k hk hs
  rw [hscale,norm_smul,Real.norm_eq_abs,abs_inv] at hu
  have hp : 0 < |w k| := abs_pos.mpr hk
  have he : ‖w‖ = |w k| := by
    calc
      ‖w‖ = |w k| * (|w k|⁻¹ * ‖w‖) := by rw [← mul_assoc,mul_inv_cancel₀ hp.ne',one_mul]
      _ = |w k| := by rw [hu,mul_one]
  by_cases h : 0 ≤ w k
  · exact Or.inl (by rw [hscale,he,abs_of_nonneg h])
  · right
    rw [hscale,he,abs_of_neg (lt_of_not_ge h),inv_neg,neg_smul,neg_neg]

/-- Rounded directions are close to one of the two original normalized
directions, preserving both antipodal cases. -/
theorem ren_normalized_slope_antipodal {δ : ℝ} (hδ : 0 < δ)
    (w : Fin d → ℝ) (k : Fin d) (hk : w k ≠ 0)
    (hs : ∀ j, |renGraphSlope w k j| ≤ 1) :
    let v := (‖renRoundedSlope δ w k‖)⁻¹ • renRoundedSlope δ w k
    ‖v - (‖w‖)⁻¹ • w‖ ≤ 2*δ ∨
      ‖v - (-((‖w‖)⁻¹ • w))‖ ≤ 2*δ := by
  dsimp
  have h := ren_normalized_slope_error hδ w k hk hs
  rcases ren_graph_slope_orientation w k hk hs with he|he
  · exact Or.inl (by rwa [he] at h)
  · exact Or.inr (by rwa [he] at h)

theorem ren_graph_intercept_bound (a w : Fin d → ℝ) (k : Fin d)
    {B : ℝ} (hB : 0 ≤ B) (ha : ∀ j, |a j| ≤ B)
    (hs : ∀ j, |renGraphSlope w k j| ≤ 1) (j : Fin d) :
    |renGraphIntercept a w k j| ≤ 2*B := by
  calc
    _ ≤ |a j|+|renGraphSlope w k j*a k| := abs_sub _ _
    _ ≤ B+1*B := by
      rw [abs_mul]
      exact add_le_add (ha j) (mul_le_mul (hs j) (ha k) (abs_nonneg _) zero_le_one)
    _ = 2*B := by ring

/-- The admissible integer coordinates for a rounded parameter of
bounded magnitude occupy one finite integer interval. -/
theorem ren_tube_mesh_index_bound {δ B : ℝ} (hδ : 0 < δ)
    (x : ℝ) (hx : |x| ≤ B) :
    -(B/δ)-1 < (⌊x/δ⌋ : ℤ) ∧ (⌊x/δ⌋ : ℤ) ≤ B/δ := by
  have h1 := Int.floor_le (x/δ)
  have h2 := Int.lt_floor_add_one (x/δ)
  have ha := abs_le.mp hx
  have h3 : -B/δ ≤ x/δ := div_le_div_of_nonneg_right ha.1 hδ.le
  have h4 := div_le_div_of_nonneg_right ha.2 hδ.le
  exact ⟨by rw [neg_div] at h3; linarith, h1.trans h4⟩

end
end Falconer
