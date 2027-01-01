import Falconer.RenActualAdapter
import Falconer.RenDistinctTubes

/-! Finite tube lists and local incidence witnesses are extracted from
the actual selected-grid relation. No independently chosen replacement
list or hypothesized label richness is introduced. -/

namespace Falconer
noncomputable section
open Classical Set MeasureTheory Metric
open scoped ENNReal RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]

/-- Moving the direction by e widens a tube by at most 2e times the
distance from its anchor. This also applies to negative coordinates and
does not require a choice of dominant coordinate chart. -/
theorem renPerpendicular_direction_lipschitz (w v z : E)
    (hw : ‖w‖ ≤ 1) (hv : ‖v‖ ≤ 1) :
    ‖renPerpendicular w z - renPerpendicular v z‖ ≤ 2*‖z‖*‖w-v‖ := by
  have he : renPerpendicular w z - renPerpendicular v z =
      ⟪z,v-w⟫ • v + ⟪z,w⟫ • (v-w) := by
    unfold renPerpendicular
    rw [inner_sub_right, sub_smul, smul_sub]
    abel
  rw [he]
  calc
    _ ≤ ‖⟪z,v-w⟫ • v‖ + ‖⟪z,w⟫ • (v-w)‖ := norm_add_le _ _
    _ ≤ 2*‖z‖*‖w-v‖ := by
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, norm_sub_rev v w]
      have h1 := abs_real_inner_le_norm z (v-w)
      rw [norm_sub_rev v w] at h1
      have h2 := abs_real_inner_le_norm z w
      have h1' : |⟪z,v-w⟫| * ‖v‖ ≤ ‖z‖*‖w-v‖ := by
        calc
          _ ≤ |⟪z,v-w⟫| * 1 := mul_le_mul_of_nonneg_left hv (abs_nonneg _)
          _ ≤ _ := by simpa using h1
      have h2' : |⟪z,w⟫| *‖w-v‖ ≤ ‖z‖*‖w-v‖ := by
        refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
        exact h2.trans (by simpa using mul_le_mul_of_nonneg_left hw (norm_nonneg z))
      linarith

/-- Actual uniform width of the rounded-direction tube in a bounded
region. The anchor itself need not lie in the perpendicular plane. -/
theorem renAnchorTube_round_direction (w v a x : E) {r e R A : ℝ}
    (hw : ‖w‖ ≤ 1) (hv : ‖v‖ ≤ 1) (he : ‖w-v‖ ≤ e)
    (hR : ‖x‖ ≤ R) (hA : ‖a‖ ≤ A) (hx : x ∈ renAnchorTube w a r) :
    x ∈ renAnchorTube v a (r+2*(R+A)*e) := by
  change ‖renPerpendicular w (x-a)‖ ≤ r at hx
  change ‖renPerpendicular v (x-a)‖ ≤ r+2*(R+A)*e
  have hdiff := renPerpendicular_direction_lipschitz v w (x-a) hv hw
  rw [norm_sub_rev v w] at hdiff
  have hz : ‖x-a‖ ≤ R+A := (norm_sub_le _ _).trans (add_le_add hR hA)
  have hz0 : 0 ≤ R+A := (norm_nonneg _).trans hz
  have herr : 2*‖x-a‖*‖w-v‖ ≤ 2*(R+A)*e := by
    gcongr
  have ht := norm_add_le (renPerpendicular v (x-a) - renPerpendicular w (x-a))
    (renPerpendicular w (x-a))
  rw [sub_add_cancel] at ht
  linarith

/-- Select each label's one actual Borel-chosen grid list. Then every
rich point has an actual anchor witness for each incident label.
The same list is used for all points. -/
theorem ren_actual_anchor_lists {n : ℕ} (hn : 0 < n)
    (α : Measure E) (G : Finset E) (m : ℕ) (width : ℝ)
    {c : ℝ} (hc : 0 ≤ c) (l : Fin n → E)
    (hl : ∀ i, l i ∈ renBadDirections α G m width (ENNReal.ofReal c)) :
    let rel := renBadSelectedRelation α G m width (ENNReal.ofReal c)
    ∃ A : Fin n → Finset E,
      (∀ i, A i ⊆ G ∧ (A i).card ≤ m ∧
        ENNReal.ofReal c ≤ α (renAnchorList (l i) (A i) width)) ∧
      (∀ i x, (l i,x) ∈ rel ↔ ∃ a ∈ A i, x ∈ renAnchorTube (l i) a width) ∧
      (∀ x ∈ renRichRegion rel l c,
        (n:ℝ)*c/4 ≤ ((Finset.univ.filter
          (fun i => ∃ a ∈ A i, x ∈ renAnchorTube (l i) a width)).card : ℝ)) := by
  classical
  dsimp only
  let rel := renBadSelectedRelation α G m width (ENNReal.ofReal c)
  choose A hA hcard hcap hfiber using fun i => renBadSelectedRelation_actual_fibre
    α G m width (ENNReal.ofReal c) (hl i)
  have hiff (i : Fin n) (x : E) :
      (l i,x) ∈ rel ↔ ∃ a ∈ A i, x ∈ renAnchorTube (l i) a width := by
    change x ∈ (fun y : E => (l i,y)) ⁻¹' rel ↔ _
    rw [hfiber i]
    simp [renAnchorList]
  refine ⟨A, fun i => ⟨hA i,hcard i,hcap i⟩,hiff,?_⟩
  intro x hx
  have hh := ren_rich_count_real hn rel l x hc hx
  unfold renOccupancy at hh
  convert hh using 3
  ext i
  simp [hiff]

/-- Every point of the original rich region has a finite family of
rounded *actual* containing tubes. The entire family is allocated by
direction lists, and if two labels share one tube their original directions
lie in the same cap. This only uses the supplied finite direction net
through its actual pointwise proximity, not a presumed deduplicated family. -/
theorem ren_actual_rounded_tube_witness {n : ℕ} (hn : 0 < n)
    (α : Measure E) (G : Finset E) (m : ℕ) (width R A e : ℝ)
    {c : ℝ} (hc : 0 ≤ c) (l v : Fin n → E)
    (hl : ∀ i, l i ∈ renBadDirections α G m width (ENNReal.ofReal c))
    (hunit : ∀ i, ‖l i‖ = 1) (hvunit : ∀ i, ‖v i‖ = 1)
    (hnear : ∀ i, ‖l i-v i‖ ≤ e) (hG : ∀ a ∈ G, ‖a‖ ≤ A)
    (X : Finset E) (hX : ∀ x ∈ X, ‖x‖ ≤ R)
    (hrich : ∀ x ∈ X, x ∈ renRichRegion
      (renBadSelectedRelation α G m width (ENNReal.ofReal c)) l c) :
    ∃ lists : Fin n → Finset (E × E), ∃ inc : E → Finset (Fin n),
    ∃ chooseTube : E → Fin n → (E × E),
      (∀ i, (lists i).card ≤ m) ∧
      (∀ x ∈ X, (n:ℝ)*c/4 ≤ (inc x).card) ∧
      (∀ x ∈ X, ∀ i ∈ inc x, chooseTube x i ∈ lists i ∧
        (chooseTube x i).1 = v i ∧ (chooseTube x i).2 ∈ G ∧
        x ∈ renAnchorTube (chooseTube x i).1 (chooseTube x i).2
          (width+2*(R+A)*e)) ∧
      ((Finset.univ.biUnion lists).card ≤ n*m) := by
  classical
  obtain ⟨B,hB,hiff,hcount⟩ := ren_actual_anchor_lists hn α G m width hc l hl
  let inc : E → Finset (Fin n) := fun x =>
    Finset.univ.filter (fun i => ∃ a ∈ B i, x ∈ renAnchorTube (l i) a width)
  let lists : Fin n → Finset (E × E) := fun i => (B i).image (fun a => (v i,a))
  have hh (x : E) (i : Fin n) (hi : i ∈ inc x) :
      ∃ a ∈ B i, x ∈ renAnchorTube (l i) a width := (Finset.mem_filter.mp hi).2
  let f : E → Fin n → (E × E) := fun x i => if h : i ∈ inc x then
    (v i,Classical.choose (hh x i h)) else (v i,0)
  refine ⟨lists,inc,f,?_,?_,?_,?_⟩
  · intro i
    exact Finset.card_image_le.trans (hB i).2.1
  · intro x hx
    exact hcount x (hrich x hx)
  · intro x hx i hi
    have h := Classical.choose_spec (hh x i hi)
    have he : f x i = (v i,Classical.choose (hh x i hi)) := by simp only [f,dif_pos hi]
    rw [he]
    refine ⟨Finset.mem_image.mpr ⟨_,h.1,rfl⟩,rfl,(hB i).1 h.1,?_⟩
    exact renAnchorTube_round_direction _ _ _ _ (hunit i).le (hvunit i).le (hnear i)
      (hX x hx) (hG _ ((hB i).1 h.1)) h.2
  · simpa using ren_total_family_bound (Finset.univ : Finset (Fin n)) lists m
      (fun i _ => Finset.card_image_le.trans (hB i).2.1)

end
end Falconer
