import Falconer.RenActualBushPhysical
import Falconer.RenKakeyaIntegral

/-! Exact volume and multilinear-expression lower bound for the actual
integer-address occupied cells used by the graph bush. Tube families
are finite subtypes of the original global canonical graph tags,
not arbitrary independently duplicated axes. -/
namespace Falconer
noncomputable section
open Classical Set Metric MeasureTheory
open scoped ENNReal RealInnerProductSpace BigOperators

variable {d m : ℕ}

/-- Actual physical occupied cell, independent of whether its mesh
index is negative or lies within any fixed root dyadic cube. -/
def renBushEuclidCell (b : OrthonormalBasis (Fin d) ℝ (RenKakeyaSpace d))
    (o : Fin d → ℝ) (δ : ℝ) (z : Fin d → ℤ) : Set (RenKakeyaSpace d) :=
  {x | renBushAddress o δ (fun j => b.repr x j) = z}

theorem renBushEuclidCell_eq_pi
    (b : OrthonormalBasis (Fin d) ℝ (RenKakeyaSpace d)) (o : Fin d → ℝ)
    {δ : ℝ} (hδ : 0 < δ) (z : Fin d → ℤ) :
    renBushEuclidCell b o δ z =
      (fun x => patchEuclidCoords d (b.repr x)) ⁻¹'
        pi univ (fun j => Ico (o j+δ*(z j:ℝ)) (o j+δ*(z j:ℝ)+δ)) := by
  ext x
  constructor
  · intro hx
    change renBushAddress o δ (fun j => b.repr x j)=z at hx
    intro j hj
    have h := renBushAddress_coordinate hδ o (fun j => b.repr x j) j
    rw [hx] at h
    exact h
  · intro hx
    change renBushAddress o δ (fun j => b.repr x j)=z
    funext j
    apply Int.floor_eq_iff.mpr
    have hj := hx j (Set.mem_univ _)
    change o j+δ*(z j:ℝ) ≤ b.repr x j ∧ b.repr x j < o j+δ*(z j:ℝ)+δ at hj
    constructor
    · apply (le_div_iff₀ hδ).mpr
      linarith [hj.1]
    · apply (div_lt_iff₀ hδ).mpr
      rw [add_mul,one_mul]
      linarith [hj.2]

theorem renBushEuclidCell_measurable
    (b : OrthonormalBasis (Fin d) ℝ (RenKakeyaSpace d)) (o : Fin d → ℝ)
    {δ : ℝ} (hδ : 0 < δ) (z : Fin d → ℤ) :
    MeasurableSet (renBushEuclidCell b o δ z) := by
  rw [renBushEuclidCell_eq_pi b o hδ z]
  exact ((patchEuclidCoords d).continuous.comp b.repr.continuous).measurable
    (MeasurableSet.pi (Set.to_countable _) (fun j _ => measurableSet_Ico))

/-- Actual Haar volume is exactly δ^d in any orthonormal frame. -/
theorem renBushEuclidCell_volume
    (b : OrthonormalBasis (Fin d) ℝ (RenKakeyaSpace d)) (o : Fin d → ℝ)
    {δ : ℝ} (hδ : 0 < δ) (z : Fin d → ℤ) :
    volume (renBushEuclidCell b o δ z) = ENNReal.ofReal δ^d := by
  rw [renBushEuclidCell_eq_pi b o hδ z]
  have hP : MeasurePreserving (fun x => patchEuclidCoords d (b.repr x)) :=
    (patchEuclidCoords_measurePreserving d).comp b.repr.measurePreserving
  let R := pi univ (fun j : Fin d => Ico (o j+δ*(z j:ℝ)) (o j+δ*(z j:ℝ)+δ))
  have hm : MeasurableSet R := MeasurableSet.pi (Set.to_countable _) (fun j _ => measurableSet_Ico)
  change volume ((fun x => patchEuclidCoords d (b.repr x)) ⁻¹' R) = _
  rw [← Measure.map_apply hP.measurable hm,hP.map_eq]
  unfold R
  rw [Real.volume_pi_Ico]
  simp

theorem renBushEuclidCell_pairwise
    (b : OrthonormalBasis (Fin d) ℝ (RenKakeyaSpace d)) (o : Fin d → ℝ)
    (δ : ℝ) (P : Finset (Fin d → ℤ)) :
    (↑P : Set (Fin d → ℤ)).PairwiseDisjoint (renBushEuclidCell b o δ) := by
  intro z hz w hw hne
  change Disjoint (renBushEuclidCell b o δ z) (renBushEuclidCell b o δ w)
  rw [Set.disjoint_left]
  intro x hx hy
  exact hne (hx.symm.trans hy)

theorem renBushEuclidCell_union_volume
    (b : OrthonormalBasis (Fin d) ℝ (RenKakeyaSpace d)) (o : Fin d → ℝ)
    {δ : ℝ} (hδ : 0 < δ) (P : Finset (Fin d → ℤ)) :
    volume (⋃ z ∈ P, renBushEuclidCell b o δ z) =
      (P.card:ℝ≥0∞)*ENNReal.ofReal δ^d := by
  rw [measure_biUnion_finset (renBushEuclidCell_pairwise b o δ P)
    (fun z _ => renBushEuclidCell_measurable b o hδ z)]
  simp [renBushEuclidCell_volume b o hδ]

/-- Multilinear lower bound for actual occupied graph cells and one
selected tube tuple per cell. Each tag is from the same original
global finite family S, and the unit axis/anchor are actual maps. -/
theorem renBushGraphKakeya_lower
    (b : OrthonormalBasis (Fin d) ℝ (RenKakeyaSpace d))
    (o : Fin d → ℝ) (P : Finset (Fin d → ℤ))
    (S : Finset (RenGraphNetTube d)) (T : Fin m → Finset ↥S)
    {δ C : ℝ} (hδ : 0 < δ) (hC : 0 ≤ C) (hm : 2 ≤ m)
    (Δ : ℝ≥0∞)
    (hhit : ∀ p ∈ P, ∃ f : Fin m → ↥S,
      (∀ i, f i ∈ T i) ∧
      (∀ i, (f i).val.hit δ (C*δ) (RenGraphNetTube.gridPoint o δ p)) ∧
      Δ ≤ renKakeyaWedge (fun i => (f i).val.physicalAxis b δ)) :
    (P.card:ℝ≥0∞)*ENNReal.ofReal δ^d*Δ^(renKakeyaExponent m) ≤
      ∫⁻ x, renKakeyaExpression T
        (fun t => t.val.physicalAnchor b δ) (fun t => t.val.physicalAxis b δ)
        (2*(d:ℝ)*(C+1)*δ) x := by
  let U := ⋃ p ∈ P, renBushEuclidCell b o δ p
  let A := fun t : ↥S => t.val.physicalAnchor b δ
  let W := fun t : ↥S => t.val.physicalAxis b δ
  let r := 2*(d:ℝ)*(C+1)*δ
  have hU : MeasurableSet U :=
    P.measurableSet_biUnion fun p _ => renBushEuclidCell_measurable b o hδ p
  have hbound : ∀ x ∈ U, Δ^(renKakeyaExponent m) ≤
      renKakeyaExpression T A W r x := by
    intro x hx
    obtain ⟨p,hp,hxp⟩ := mem_iUnion₂.mp hx
    obtain ⟨f,hf,hF,hΔ⟩ := hhit p hp
    exact renKakeyaExpression_witness T A W r hm x Δ f hf
      (fun i => RenGraphNetTube.physical_cell_subset b o hδ hC (f i).val p (hF i) hxp) hΔ
  calc
    _ = Δ^(renKakeyaExponent m) * volume U := by
      rw [renBushEuclidCell_union_volume b o hδ]; ring
    _ = ∫⁻ x, U.indicator (fun _ => Δ^(renKakeyaExponent m)) x :=
      (lintegral_indicator_const hU _).symm
    _ ≤ _ := by
      apply lintegral_mono
      intro x
      by_cases hx : x ∈ U
      · rw [indicator_of_mem hx]
        exact hbound x hx
      · rw [indicator_of_not_mem hx]
        exact bot_le

/-- Actual graph-cell count from the separately stated deep CV
inequality. The fine-cell volume cancels exactly; enlargement costs
only ((2d(C+1))^d), independent of the original mesh scale. -/
theorem renBushGraphKakeya_count_of_CV
    (b : OrthonormalBasis (Fin d) ℝ (RenKakeyaSpace d))
    (o : Fin d → ℝ) (P : Finset (Fin d → ℤ))
    (S : Finset (RenGraphNetTube d)) (T : Fin m → Finset ↥S)
    {δ C : ℝ} (hδ : 0 < δ) (hC : 0 ≤ C) (hm : 2 ≤ m) (hd : 0 < d)
    (Δ K : ℝ≥0∞) (hCV : renCarberyValdimarssonBound d m K)
    (hhit : ∀ p ∈ P, ∃ f : Fin m → ↥S,
      (∀ i, f i ∈ T i) ∧
      (∀ i, (f i).val.hit δ (C*δ) (RenGraphNetTube.gridPoint o δ p)) ∧
      Δ ≤ renKakeyaWedge (fun i => (f i).val.physicalAxis b δ)) :
    (P.card:ℝ≥0∞)*Δ^(renKakeyaExponent m) ≤
      K*ENNReal.ofReal (2*(d:ℝ)*(C+1))^d*
        ∏ i, ((T i).card:ℝ≥0∞)^(renKakeyaExponent m) := by
  let L := 2*(d:ℝ)*(C+1)
  have hL : 0 < L := by dsimp [L]; positivity
  have hlow := renBushGraphKakeya_lower b o P S T hδ hC hm Δ hhit
  have hu := hCV ↥S T (fun t => t.val.physicalAnchor b δ) (fun t => t.val.physicalAxis b δ)
    (fun t => RenGraphNetTube.physicalAxis_unit b δ t.val) (L*δ) (by positivity)
  have h := hlow.trans hu
  rw [ENNReal.ofReal_mul hL.le,mul_pow] at h
  have hp0 : ENNReal.ofReal δ^d ≠ 0 := pow_ne_zero _ ((ENNReal.ofReal_pos.mpr hδ).ne')
  have hpf : ENNReal.ofReal δ^d ≠ ⊤ := by
    rw [← ENNReal.ofReal_pow hδ.le]; exact ENNReal.ofReal_ne_top
  apply (ENNReal.mul_le_mul_left hp0 hpf).mp
  convert h using 1 <;> ring

/-- Tagged incident family at a frozen secondary witness. It contains
exactly the tags from the original global family assigned to that
vertex by the single retained incidence relation. -/
def renBushFrozenFamily (S : Finset (RenGraphNetTube d))
    (E : Finset ((Fin d → ℤ) × RenGraphNetTube d)) (q : Fin d → ℤ) :
    Finset ↥S := S.attach.filter (fun t => (q,t.val) ∈ E)

theorem renBushFrozenFamily_card (S : Finset (RenGraphNetTube d))
    (E : Finset ((Fin d → ℤ) × RenGraphNetTube d)) (q : Fin d → ℤ) :
    (renBushFrozenFamily S E q).card = (RenGraphNetTube.pointBush S E q).card := by
  have he : (renBushFrozenFamily S E q).image Subtype.val =
      RenGraphNetTube.pointBush S E q := by
    ext t
    constructor
    · intro ht
      obtain ⟨t',ht',rfl⟩ := Finset.mem_image.mp ht
      exact Finset.mem_filter.mpr ⟨t'.property,(Finset.mem_filter.mp ht').2⟩
    · intro ht
      have h := Finset.mem_filter.mp ht
      exact Finset.mem_image.mpr ⟨⟨t,h.1⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_attach _ _,h.2⟩,rfl⟩
  rw [← he,Finset.card_image_of_injective _ Subtype.val_injective]

/-- The actual graph count at a tuple of frozen secondary witnesses
uses only their assigned original tube families. There is no assumption
that independent geometric tube lists match the retained edges. -/
theorem renBushGraphKakeya_frozen_count
    (b : OrthonormalBasis (Fin d) ℝ (RenKakeyaSpace d))
    (o : Fin d → ℝ) (P₀ : Finset (Fin d → ℤ))
    (S : Finset (RenGraphNetTube d))
    (E : Finset ((Fin d → ℤ) × RenGraphNetTube d)) (q : Fin m → Fin d → ℤ)
    {δ C : ℝ} (hδ : 0 < δ) (hC : 0 ≤ C) (hm : 2 ≤ m) (hd : 0 < d)
    (Δ K : ℝ≥0∞) (hCV : renCarberyValdimarssonBound d m K)
    (hHit : ∀ p ∈ P₀, ∀ t ∈ S, (p,t) ∈ E →
      t.hit δ (C*δ) (RenGraphNetTube.gridPoint o δ p))
    (hWitness : ∀ p ∈ P₀, ∃ f : Fin m → RenGraphNetTube d,
      (∀ i, f i ∈ S ∧ (p,f i) ∈ E ∧ (q i,f i) ∈ E) ∧
      Δ ≤ renKakeyaWedge (fun i => (f i).physicalAxis b δ)) :
    (P₀.card:ℝ≥0∞)*Δ^(renKakeyaExponent m) ≤
      K*ENNReal.ofReal (2*(d:ℝ)*(C+1))^d*
        ∏ i, (((RenGraphNetTube.pointBush S E (q i)).card:ℝ≥0∞))^(renKakeyaExponent m) := by
  let T := fun i => renBushFrozenFamily S E (q i)
  have hh : ∀ p ∈ P₀, ∃ f : Fin m → ↥S,
      (∀ i, f i ∈ T i) ∧
      (∀ i, (f i).val.hit δ (C*δ) (RenGraphNetTube.gridPoint o δ p)) ∧
      Δ ≤ renKakeyaWedge (fun i => (f i).val.physicalAxis b δ) := by
    intro p hp
    obtain ⟨f,hf,hΔ⟩ := hWitness p hp
    refine ⟨fun i => ⟨f i,(hf i).1⟩,?_,?_,hΔ⟩
    · intro i
      exact Finset.mem_filter.mpr ⟨Finset.mem_attach _ _,(hf i).2.2⟩
    · intro i
      exact hHit p hp (f i) (hf i).1 (hf i).2.1
  have H := renBushGraphKakeya_count_of_CV b o P₀ S T hδ hC hm hd Δ K hCV hh
  simpa only [T,renBushFrozenFamily_card] using H

/-- Actual frozen-family upper bound from a common real degree
bound, ready for the numerical Ren contradiction. -/
theorem renBushGraphKakeya_frozen_degree
    (b : OrthonormalBasis (Fin d) ℝ (RenKakeyaSpace d))
    (o : Fin d → ℝ) (P₀ : Finset (Fin d → ℤ))
    (S : Finset (RenGraphNetTube d))
    (E : Finset ((Fin d → ℤ) × RenGraphNetTube d)) (q : Fin m → Fin d → ℤ)
    {δ C M : ℝ} (hδ : 0 < δ) (hC : 0 ≤ C) (hm : 2 ≤ m) (hd : 0 < d)
    (Δ K : ℝ≥0∞) (hCV : renCarberyValdimarssonBound d m K)
    (hHit : ∀ p ∈ P₀, ∀ t ∈ S, (p,t) ∈ E →
      t.hit δ (C*δ) (RenGraphNetTube.gridPoint o δ p))
    (hWitness : ∀ p ∈ P₀, ∃ f : Fin m → RenGraphNetTube d,
      (∀ i, f i ∈ S ∧ (p,f i) ∈ E ∧ (q i,f i) ∈ E) ∧
      Δ ≤ renKakeyaWedge (fun i => (f i).physicalAxis b δ))
    (hDegree : ∀ i, ((RenGraphNetTube.pointBush S E (q i)).card:ℝ) ≤ M) :
    (P₀.card:ℝ≥0∞)*Δ^(renKakeyaExponent m) ≤
      K*ENNReal.ofReal (2*(d:ℝ)*(C+1))^d*
        (ENNReal.ofReal M^(renKakeyaExponent m))^m := by
  have H := renBushGraphKakeya_frozen_count b o P₀ S E q hδ hC hm hd Δ K hCV hHit hWitness
  refine H.trans ?_
  apply mul_le_mul_left'
  calc
    _ ≤ ∏ _i : Fin m, ENNReal.ofReal M^(renKakeyaExponent m) := by
      apply Finset.prod_le_prod'
      intro i hi
      apply ENNReal.rpow_le_rpow _ (renKakeyaExponent_pos hm).le
      rw [← ENNReal.ofReal_natCast]
      exact ENNReal.ofReal_le_ofReal (hDegree i)
    _ = _ := by simp

end
end Falconer
