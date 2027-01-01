import Falconer.RenActualTubeWitness
import Falconer.RenActualSeparated

/-! Geometric cap/plane counting after the actual finite lists have
been rounded, without assuming that the rounded directions are distinct.
The tests measure true orthogonal projection residuals. -/
namespace Falconer
noncomputable section
open Classical Set Metric MeasureTheory
open scoped ENNReal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [MeasurableSpace (E →L[ℝ] E)] [BorelSpace (E →L[ℝ] E)]

theorem renNetGood_test (R : ℝ) (m N : ℕ) (tags : Finset (Fin 3))
    (b : Fin 3 → ℝ) (A : ℝ) {n : ℕ} (x : Fin n → E)
    (hgood : x ∉ renNetBad R m N tags b A)
    (tag : Fin 3) (htag : tag ∈ tags) (r : ℝ)
    (hr : renDepthRadius N ≤ r) (hr1 : r ≤ 1) (B : Set E)
    (hB : renRawTest R m tag r B) :
    (renSampleOccupancy B x : ℝ) ≤ A*2^(b tag)*r^(b tag) := by
  apply le_of_not_gt
  intro hh
  exact hgood ⟨tag,htag,r,hr,hr1,B,hB,hh⟩

/-- Bound each rounded tube's label multiplicity by the true cap test
at its unit axis direction. -/
theorem ren_actual_tube_fiber {n : ℕ} (l : Fin n → E)
    (inc : Finset (Fin n)) (f : Fin n → E × E) (δ L : ℝ)
    (hunit : ∀ i, l i ∈ sphere (0:E) 1)
    (haxis : ∀ i ∈ inc, (f i).1 ∈ sphere (0:E) 1)
    (hnear : ∀ i ∈ inc, dist (l i) (f i).1 ≤ δ)
    (hcap : ∀ v ∈ sphere (0:E) 1,
      (renSampleOccupancy (sphere (0:E) 1 ∩ closedBall v δ) l : ℝ) ≤ L) :
    ∀ t ∈ inc.image f, (((inc.filter (fun i => f i = t)).card : ℝ)) ≤ L := by
  classical
  intro t ht
  obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp ht
  -- use actual label filter
  have ht := hcap (f i).1 (haxis i hi)
  refine le_trans ?_ ht
  rw [renSampleOccupancy_filter]
  apply Nat.cast_le.mpr
  apply Finset.card_le_card
  intro j hj
  obtain ⟨hj,hEq⟩ := Finset.mem_filter.mp hj
  have h := hnear j hj
  rw [hEq] at h
  simp only [Finset.mem_filter]
  exact ⟨Finset.mem_univ _,hunit j,mem_closedBall.mpr h⟩

/-- Orthogonal-residual direction tests transfer through rounding with
an additive 2δ error (a conservative operator norm bound). -/
theorem ren_projection_round_residual (W : Submodule ℝ E) (x y : E)
    {r δ : ℝ} (hnear : dist x y ≤ δ) (hr : ‖y-renProjection W y‖ ≤ r) :
    ‖x-renProjection W x‖ ≤ r+2*δ := by
  rw [dist_eq_norm] at hnear
  have hP := (renProjection W).le_opNorm (x-y)
  have hP' : ‖renProjection W (x-y)‖ ≤ ‖x-y‖ :=
    hP.trans (by simpa using mul_le_mul_of_nonneg_right (renProjection_norm W) (norm_nonneg (x-y)))
  have he : (x-renProjection W x) - (y-renProjection W y) =
      (x-y)-renProjection W (x-y) := by rw [map_sub]; abel
  have hd : ‖(x-renProjection W x) - (y-renProjection W y)‖ ≤ 2*δ := by
    rw [he]
    linarith [norm_sub_le (x-y) (renProjection W (x-y))]
  have hb := norm_add_le ((x-renProjection W x)-(y-renProjection W y)) (y-renProjection W y)
  rw [sub_add_cancel] at hb
  linarith

theorem ren_actual_tube_plane_count {n : ℕ} (l : Fin n → E)
    (inc : Finset (Fin n)) (f : Fin n → E × E) (W : Submodule ℝ E) (r δ : ℝ)
    (hunit : ∀ i, l i ∈ sphere (0:E) 1)
    (hnear : ∀ i ∈ inc, dist (l i) (f i).1 ≤ δ) :
    ((inc.image f).filter (fun t => ‖t.1-renProjection W t.1‖ ≤ r)).card ≤
      renSampleOccupancy (sphere (0:E) 1 ∩ {x | ‖x-renProjection W x‖ ≤ r+2*δ}) l := by
  classical
  have hh := ren_test_card_le_label_count inc f
    (fun t => ‖t.1-renProjection W t.1‖ ≤ r)
    (fun i => l i ∈ sphere (0:E) 1 ∩ {x | ‖x-renProjection W x‖ ≤ r+2*δ})
    (fun i hi htest => ⟨hunit i,ren_projection_round_residual W _ _ (hnear i hi) htest⟩)
  refine hh.trans ?_
  rw [renSampleOccupancy_filter]
  apply Finset.card_le_card
  intro i hi
  simp only [Finset.mem_filter]
  exact ⟨Finset.mem_univ _,(Finset.mem_filter.mp hi).2⟩

theorem ren_actual_tube_cap_count {n : ℕ} (l : Fin n → E)
    (inc : Finset (Fin n)) (f : Fin n → E × E) (v : E) (r δ : ℝ)
    (hunit : ∀ i, l i ∈ sphere (0:E) 1)
    (hnear : ∀ i ∈ inc, dist (l i) (f i).1 ≤ δ) :
    ((inc.image f).filter (fun t => dist t.1 v ≤ r)).card ≤
      renSampleOccupancy (sphere (0:E) 1 ∩ closedBall v (r+δ)) l := by
  classical
  have hh := ren_test_card_le_label_count inc f
    (fun t => dist t.1 v ≤ r)
    (fun i => l i ∈ sphere (0:E) 1 ∩ closedBall v (r+δ))
    (fun i hi htest => ⟨hunit i,mem_closedBall.mpr
      ((dist_triangle (l i) (f i).1 v).trans (by linarith [hnear i hi]))⟩)
  refine hh.trans ?_
  rw [renSampleOccupancy_filter]
  apply Finset.card_le_card
  intro i hi
  simp only [Finset.mem_filter]
  exact ⟨Finset.mem_univ _,(Finset.mem_filter.mp hi).2⟩

end
end Falconer
