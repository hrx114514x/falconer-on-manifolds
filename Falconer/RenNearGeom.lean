import Falconer.RenNearGrid

/-! Actual near-axis straight tube and closed child-box geometry.
Width is at most the child side and slope is at most 1/R. -/
namespace Falconer
noncomputable section
open Set
open scoped ENNReal BigOperators
open Classical
set_option maxHeartbeats 2000000

variable {κ : Type*} [Fintype κ]

def renNearTube (a v : κ → ℝ) (w : ℝ) : Set (κ → ℝ) :=
  {x | ∃ s : ℝ, ∀ j, |x j-(a j+s*v j)| ≤ w}

def renNearCell (o : κ → ℝ) (b : ℝ) {R : ℕ} (u : κ → Fin R) : Set (κ → ℝ) :=
  {x | ∀ j, o j+b*(u j).val ≤ x j ∧ x j ≤ o j+b*((u j).val+1)}

theorem renNearCell_parent_dist (o : κ → ℝ) {b : ℝ} {R : ℕ}
    (hb : 0 ≤ b) (u u' : κ → Fin R)
    {x y : κ → ℝ} (hx : x ∈ renNearCell o b u) (hy : y ∈ renNearCell o b u') (j : κ) :
    |x j-y j| ≤ b*R := by
  have hxj := hx j
  have hyj := hy j
  have hu : (u j).val+1 ≤ R := (u j).isLt
  have hu' : (u' j).val+1 ≤ R := (u' j).isLt
  have huR : ((u j).val:ℝ)+1 ≤ R := by exact_mod_cast hu
  have hu'R : ((u' j).val:ℝ)+1 ≤ R := by exact_mod_cast hu'
  have h0 : (0:ℝ) ≤ (u j).val := by positivity
  have h0' : (0:ℝ) ≤ (u' j).val := by positivity
  apply abs_le.mpr
  constructor <;> nlinarith [mul_nonneg hb h0,mul_nonneg hb h0',mul_le_mul_of_nonneg_left huR hb,mul_le_mul_of_nonneg_left hu'R hb]

theorem renNearTube_bin_dist (a v o : κ → ℝ) (i : κ)
    {b w : ℝ} {R : ℕ} (hb : 0 < b) (hw : w ≤ b) (hR : 1 ≤ R)
    (hslope : ∀ j ≠ i, (R:ℝ)*|v j| ≤ |v i|)
    (u u' : κ → Fin R) {x y : κ → ℝ}
    (hx : x ∈ renNearCell o b u ∩ renNearTube a v w)
    (hy : y ∈ renNearCell o b u' ∩ renNearTube a v w)
    (j : κ) (hj : j ≠ i) :
    |((u j).val:ℝ)-(u' j).val| ≤ 6 := by
  obtain ⟨hx, s, hs⟩ := hx
  obtain ⟨hy, t, ht⟩ := hy
  have haxis : |s-t| * |v i| ≤ b*R+2*w := by
    have h1 := abs_sub_le (a i+s*v i) (x i) (a i+t*v i)
    have h2 := abs_sub_le (x i) (y i) (a i+t*v i)
    have h3 := renNearCell_parent_dist o hb.le u u' hx hy i
    have h4 := hs i
    have h5 := ht i
    rw [abs_sub_comm] at h4
    have he : |s-t| * |v i| = |a i+s*v i-(a i+t*v i)| := by rw [← abs_mul]; congr 1; ring
    rw [he]
    linarith
  have hR' : (1:ℝ) ≤ R := by exact_mod_cast hR
  have hsmall : |s-t| * |v j| ≤ 3*b := by
    have hh := mul_le_mul_of_nonneg_left (hslope j hj) (abs_nonneg (s-t))
    have hh' : (R:ℝ)*(|s-t| * |v j|) ≤ (R:ℝ)*(3*b) := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hR') hb.le]
    exact le_of_mul_le_mul_left hh' (by linarith)
  have hxy : |x j-y j| ≤ 5*b := by
    have h1 := abs_sub_le (x j) (a j+s*v j) (y j)
    have h2 := abs_sub_le (a j+s*v j) (a j+t*v j) (y j)
    have h3 := hs j
    have h4 := ht j
    rw [abs_sub_comm] at h4
    have he : |s-t| * |v j| = |a j+s*v j-(a j+t*v j)| := by rw [← abs_mul]; congr 1; ring
    rw [he] at hsmall
    linarith
  have hxj := hx j
  have hyj := hy j
  have hxy' := abs_le.mp hxy
  apply abs_le.mpr
  constructor
  · by_contra! hbad
    have hm := mul_lt_mul_of_pos_left hbad hb
    nlinarith [hxj.1,hxj.2,hyj.1,hyj.2,hxy'.1,hxy'.2]
  · by_contra! hbad
    have hm := mul_lt_mul_of_pos_left hbad hb
    nlinarith [hxj.1,hxj.2,hyj.1,hyj.2,hxy'.1,hxy'.2]

end
end Falconer
