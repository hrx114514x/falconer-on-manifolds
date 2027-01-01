import Falconer.RenActualCanonicalFamily

/-! The final multiplicity and angular tests for the sign-separated
canonical family. A cap may have two signs; a plane band is symmetric,
so no new factor is needed in the plane counting bound. -/

namespace Falconer
noncomputable section
open Classical Set Metric
open scoped ENNReal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [MeasurableSpace (E →L[ℝ] E)] [BorelSpace (E →L[ℝ] E)]

theorem ren_neg_sphere (v : E) (hv : v ∈ sphere (0:E) 1) : -v ∈ sphere (0:E) 1 := by
  simpa [mem_sphere,dist_zero_right,norm_neg] using hv

theorem ren_actual_signed_fiber {n : ℕ} (l : Fin n → E)
    (inc : Finset (Fin n)) (f : Fin n → E × E) (δ L : ℝ)
    (hunit : ∀ i, l i ∈ sphere (0:E) 1)
    (haxis : ∀ i ∈ inc, (f i).1 ∈ sphere (0:E) 1)
    (hnear : ∀ i ∈ inc, dist (l i) (f i).1 ≤ δ ∨ dist (l i) (-(f i).1) ≤ δ)
    (hcap : ∀ v ∈ sphere (0:E) 1,
      (renSampleOccupancy (sphere (0:E) 1 ∩ closedBall v δ) l : ℝ) ≤ L) :
    ∀ t ∈ inc.image f, (((inc.filter (fun i => f i = t)).card : ℝ)) ≤ 2*L := by
  classical
  intro t ht
  obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp ht
  let A (v : E) := inc.filter (fun j => dist (l j) v ≤ δ)
  have hcard (v : E) (hv : v ∈ sphere (0:E) 1) : (A v).card ≤ L := by
    refine le_trans ?_ (hcap v hv)
    rw [renSampleOccupancy_filter]
    apply Nat.cast_le.mpr
    apply Finset.card_le_card
    intro j hj
    have h := (Finset.mem_filter.mp hj).2
    simp only [Finset.mem_filter]
    exact ⟨Finset.mem_univ _,hunit j,mem_closedBall.mpr h⟩
  have hsub : inc.filter (fun j => f j = f i) ⊆ A (f i).1 ∪ A (-(f i).1) := by
    intro j hj
    obtain ⟨hj,he⟩ := Finset.mem_filter.mp hj
    have h := hnear j hj
    rw [he] at h
    rcases h with h|h
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hj,h⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hj,h⟩)
  have hh := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  have hh' : (((inc.filter (fun j => f j = f i)).card : ℝ)) ≤
      (A (f i).1).card + (A (-(f i).1)).card := by exact_mod_cast hh
  linarith [hcard (f i).1 (haxis i hi), hcard (-(f i).1) (ren_neg_sphere _ (haxis i hi))]

theorem ren_actual_signed_plane_count {n : ℕ} (l : Fin n → E)
    (inc : Finset (Fin n)) (f : Fin n → E × E) (W : Submodule ℝ E) (r δ : ℝ)
    (hunit : ∀ i, l i ∈ sphere (0:E) 1)
    (hnear : ∀ i ∈ inc, dist (l i) (f i).1 ≤ δ ∨ dist (l i) (-(f i).1) ≤ δ) :
    ((inc.image f).filter (fun t => ‖t.1-renProjection W t.1‖ ≤ r)).card ≤
      renSampleOccupancy (sphere (0:E) 1 ∩ {x | ‖x-renProjection W x‖ ≤ r+2*δ}) l := by
  classical
  have hR (i : Fin n) (hi : i ∈ inc) (ht : ‖(f i).1 - renProjection W (f i).1‖ ≤ r) :
      ‖l i - renProjection W (l i)‖ ≤ r+2*δ := by
    rcases hnear i hi with h|h
    · exact ren_projection_round_residual W _ _ h ht
    · apply ren_projection_round_residual W _ (-(f i).1) h
      rwa [map_neg,neg_sub_neg,norm_sub_rev]
  have hh := ren_test_card_le_label_count inc f
    (fun t => ‖t.1-renProjection W t.1‖ ≤ r)
    (fun i => l i ∈ sphere (0:E) 1 ∩ {x | ‖x-renProjection W x‖ ≤ r+2*δ})
    (fun i hi htest => ⟨hunit i,hR i hi htest⟩)
  refine hh.trans ?_
  rw [renSampleOccupancy_filter]
  apply Finset.card_le_card
  intro i hi
  simp only [Finset.mem_filter]
  exact ⟨Finset.mem_univ _,(Finset.mem_filter.mp hi).2⟩

theorem ren_actual_signed_cap_count {n : ℕ} (l : Fin n → E)
    (inc : Finset (Fin n)) (f : Fin n → E × E) (v : E) (r δ : ℝ)
    (hunit : ∀ i, l i ∈ sphere (0:E) 1)
    (hnear : ∀ i ∈ inc, dist (l i) (f i).1 ≤ δ ∨ dist (l i) (-(f i).1) ≤ δ) :
    ((inc.image f).filter (fun t => dist t.1 v ≤ r)).card ≤
      renSampleOccupancy (sphere (0:E) 1 ∩ closedBall v (r+δ)) l +
      renSampleOccupancy (sphere (0:E) 1 ∩ closedBall (-v) (r+δ)) l := by
  classical
  let A := sphere (0:E) 1 ∩ closedBall v (r+δ)
  let B := sphere (0:E) 1 ∩ closedBall (-v) (r+δ)
  have hR (i : Fin n) (hi : i ∈ inc) (ht : dist (f i).1 v ≤ r) :
      l i ∈ A ∪ B := by
    rcases hnear i hi with h|h
    · exact Or.inl ⟨hunit i,mem_closedBall.mpr
        ((dist_triangle (l i) (f i).1 v).trans (by linarith))⟩
    · have h2 := dist_triangle (l i) (-(f i).1) (-v)
      have he : dist (-(f i).1) (-v) = dist (f i).1 v := dist_neg_neg _ _
      rw [he] at h2
      exact Or.inr ⟨hunit i,mem_closedBall.mpr (h2.trans (by linarith))⟩
  have hh := ren_test_card_le_label_count inc f (fun t => dist t.1 v ≤ r)
    (fun i => l i ∈ A ∪ B) hR
  refine hh.trans ?_
  rw [renSampleOccupancy_filter,renSampleOccupancy_filter]
  have hsub : inc.filter (fun i => l i ∈ A ∪ B) ⊆
      (Finset.univ.filter (fun i => l i ∈ A)) ∪ Finset.univ.filter (fun i => l i ∈ B) := by
    intro i hi
    rcases (Finset.mem_filter.mp hi).2 with h|h
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)
  have hle := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  simpa [A,B] using hle

end
end Falconer
