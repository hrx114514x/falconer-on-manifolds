import Falconer.PlateActualDiffuseLimitCaps

/-! Measurability, rectangular complexity, and preservation of positive
subrelations under near-full mass selection. -/
open Set MeasureTheory Filter
open scoped ENNReal BigOperators
namespace Falconer
noncomputable section

/-- A sequence with mass arbitrarily near one eventually meets each
fixed, positive outer-measure set in positive mass; only the selected
sets themselves need to be measurable. -/
theorem plateNearFull_meets_positive {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (G : ℕ → Set Ω)
    (hG : ∀ n, MeasurableSet (G n))
    (hnear : ∀ θ : ℝ, 0 ≤ θ → θ < 1 → ∀ᶠ n : ℕ in atTop, ENNReal.ofReal θ ≤ μ (G n))
    (R : Set Ω) (hR : 0 < μ R) :
    ∀ᶠ n : ℕ in atTop, 0 < μ (R ∩ G n) := by
  have hRfinite : μ R ≠ ⊤ := measure_ne_top _ _
  have hRp : 0 < (μ R).toReal := ENNReal.toReal_pos hR.ne' hRfinite
  have hR1 : (μ R).toReal ≤ 1 := by
    have h := ENNReal.toReal_mono (show μ univ ≠ ⊤ by simp) (measure_mono (subset_univ R))
    simpa using h
  let θ := 1-(μ R).toReal/2
  have hθ : 0 ≤ θ := by dsimp [θ]; linarith
  have hθ1 : θ < 1 := by dsimp [θ]; linarith
  filter_upwards [hnear θ hθ hθ1] with n hn
  by_contra! hzero
  have hzero' : μ (R ∩ G n) = 0 := le_antisymm hzero bot_le
  have he := measure_union_add_inter (μ:=μ) R (hG n)
  rw [hzero',add_zero] at he
  have hsum : μ R + μ (G n) ≤ μ univ := by rw [← he]; exact measure_mono (subset_univ _)
  have hr := ENNReal.toReal_mono (show μ univ ≠ ⊤ by simp) hsum
  rw [ENNReal.toReal_add hRfinite (measure_ne_top _ _)] at hr
  simp only [measure_univ,ENNReal.toReal_one] at hr
  have hg := ENNReal.toReal_mono (measure_ne_top μ _) hn
  rw [ENNReal.toReal_ofReal hθ] at hg
  dsimp [θ] at hg
  linarith

namespace FrostmanCube
variable {d e : ℕ}

/-- Every table, and hence its actual limiting relation, is measurable. -/
theorem plateCoarseSet_limit_measurable (C : FrostmanCube d) (D : FrostmanCube e)
    (G : ℕ → Finset (PlateAddr d × PlateAddr e)) (ω : ℝ) :
    MeasurableSet (⋂ N, plateCoarseSet C D G ω N) :=
  MeasurableSet.iInter fun _ => plateTableSet_measurable C D _

/-- The coarse approximation is a union of at most 2^(dωN)
actual grouped rectangles, one for each source cell. Their second
factors can be arbitrary unions of the opposite grid cells. -/
theorem plateCoarseSet_grouped_rectangles (C : FrostmanCube d) (D : FrostmanCube e)
    (G : ℕ → Finset (PlateAddr d × PlateAddr e))
    (ω : ℝ) (hω : 0 ≤ ω) (hω1 : ω ≤ 1)
    (hG : ∀ j, plateDepth j (G j)) (N : ℕ) :
    ∃ A : Finset (PlateAddr d), (A.card:ℝ) ≤ (2:ℝ)^((d:ℝ)*ω*N) ∧
      plateCoarseSet C D G ω N =
        ⋃ a ∈ A, (C.descend a).carrier ×ˢ plateRowSet D (G (plateCoarseDepth ω N)) a ∧
      (∀ a ∈ A, MeasurableSet (C.descend a).carrier ∧
        MeasurableSet (plateRowSet D (G (plateCoarseDepth ω N)) a)) := by
  refine ⟨(G (plateCoarseDepth ω N)).image Prod.fst,
    plateCoarseSet_row_count G ω hω hω1 hG N,?_,?_⟩
  · exact plateTable_row_repr C D _ _ (fun p hp => Finset.mem_image_of_mem _ hp)
  · intro a ha
    refine ⟨?_,plateRowSet_measurable D _ a⟩
    have he : (C.descend a).carrier = ⋂ i : Fin d,
      (fun x : Fin d → ℝ => x i) ⁻¹' Ico ((C.descend a).origin i)
        ((C.descend a).origin i + (C.descend a).side) := by
        ext x; simp [carrier]
    rw [he]
    exact MeasurableSet.iInter fun i => (measurable_pi_apply i) measurableSet_Ico

/-- The raw ungrouped grid rectangle count also has its literal
2^((d+e)ωN) upper bound. -/
theorem plateCoarseSet_raw_rectangles_count (G : ℕ → Finset (PlateAddr d × PlateAddr e))
    (ω : ℝ) (hω : 0 ≤ ω) (hω1 : ω ≤ 1)
    (hG : ∀ j, plateDepth j (G j)) (N : ℕ) :
    ((G (plateCoarseDepth ω N)).card:ℝ) ≤ (2:ℝ)^(((d:ℝ)+(e:ℝ))*ω*N) := by
  let j := plateCoarseDepth ω N
  have hsub : G j ⊆ (frontier j ([] : PlateAddr d)) ×ˢ (frontier j ([] : PlateAddr e)) := by
    intro p hp
    obtain ⟨ha,hb⟩ := hG j p hp
    exact Finset.mem_product.mpr ⟨(frontier_spec j).mpr ⟨p.1,ha,by simp⟩,
      (frontier_spec j).mpr ⟨p.2,hb,by simp⟩⟩
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_product, frontier_card_exact, frontier_card_exact, ← pow_add, ← add_mul] at hcard
  have hcard' : ((G j).card:ℝ) ≤ (2:ℝ)^((d+e)*j : ℕ) := by exact_mod_cast hcard
  apply hcard'.trans
  rw [← Real.rpow_natCast]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  push_cast
  have hj := (plate_coarse_depth_bounds hω hω1 N).2.2
  simpa [j,mul_assoc] using (mul_le_mul_of_nonneg_left hj (show 0 ≤ (d:ℝ)+(e:ℝ) by positivity))

end FrostmanCube
end
end Falconer
