import Falconer.FrostmanTreeLimit
import Falconer.FrostmanGridLevel
import Falconer.Frostman

/-! Compact-set Frostman construction in finite real coordinate space
with the product sup metric. The weak limit lives on the compact set,
and only then is pushed into the ambient space. -/
open Set MeasureTheory Metric
open scoped ENNReal NNReal
namespace Falconer

theorem exists_frostman_probability_of_grid {d : ℕ} {E : Set (Fin d → ℝ)}
    (hE : IsCompact E) {s : ℝ≥0} (hs : ↑s < dimH E)
    (Q : FrostmanCube d) (hQ : E ⊆ Q.carrier)
    (hscale : ∀ r : ℝ, 0 < r → r ≤ Q.side →
      ∃ n : ℕ, r ≤ Q.side / 2 ^ n ∧ Q.side / 2 ^ n ≤ 2*r) :
    ∃ μ : ProbabilityMeasure (Fin d → ℝ),
      (μ : Measure (Fin d → ℝ)) Eᶜ = 0 ∧ FrostmanBound (μ : Measure (Fin d → ℝ)) s := by
  classical
  letI : CompactSpace E := isCompact_iff_compactSpace.mp hE
  let f : E → (Fin d → ℝ) := Subtype.val
  have hf : Continuous f := continuous_subtype_val
  let region : List (Fin d → Bool) → Set E := fun p ↦ f ⁻¹' (Q.descend p).carrier
  let D : List (Fin d → Bool) → ℝ≥0∞ := fun p ↦ ENNReal.ofReal (Q.descend p).side
  have hd : ↑s < dimH (region []) := by
    have he : f '' region [] = E := by
      ext x
      constructor
      · rintro ⟨y,_,rfl⟩
        exact y.property
      · intro hx
        exact ⟨⟨x,hx⟩,hQ hx,rfl⟩
    rw [← (isometry_subtype_coe (s := E)).dimH_image (region []), he]
    exact hs
  have hcov (p : List (Fin d → Bool)) :
      region p ⊆ ⋃ j ∈ FrostmanCube.children p, region j := by
    intro x hx
    obtain ⟨q,hq,hxq⟩ := Q.children_cover p hx
    exact mem_iUnion.mpr ⟨q,mem_iUnion.mpr ⟨hq,hxq⟩⟩
  have hsub : ∀ p q, q ∈ FrostmanCube.children p → region q ⊆ region p :=
    fun _ _ hq _ hx ↦ Q.children_sub hq hx
  have hdiam (p : List (Fin d → Bool)) : EMetric.diam (region p) ≤ D p := by
    apply EMetric.diam_le_iff.mpr
    intro x hx y hy
    rw [edist_dist]
    exact ENNReal.ofReal_le_ofReal ((Q.descend p).dist_le_side hx hy)
  have hcell (p : List (Fin d → Bool)) : MeasurableSet (region p) := by
    apply hf.measurable _
    have he : (Q.descend p).carrier = ⋂ i : Fin d,
        {x : Fin d → ℝ | (Q.descend p).origin i ≤ x i} ∩
        {x : Fin d → ℝ | x i < (Q.descend p).origin i + (Q.descend p).side} := by
      ext x
      simp [FrostmanCube.carrier]
    rw [he]
    exact MeasurableSet.iInter fun i ↦
      (isClosed_le continuous_const (continuous_apply i)).measurableSet.inter
        (isOpen_lt (continuous_apply i) continuous_const).measurableSet
  let J := (Fin d → ℝ) × {r : ℝ // 0 < r}
  let U : J → Set E := fun j ↦ f ⁻¹' ball j.1 j.2
  let B : J → ℝ≥0∞ := fun j ↦ (7 ^ d : ℕ) * ENNReal.ofReal (2 * (j.2 : ℝ)) ^ (s:ℝ)
  have hlevel (j : J) : ∃ n, frostmanLevelCost FrostmanCube.children
      (fun i ↦ if (U j ∩ region i).Nonempty then D i ^ (s:ℝ) else 0) n [] ≤ B j := by
    let r := (j.2 : ℝ)
    have hr := j.2.property
    by_cases hsmall : r ≤ Q.side
    · obtain ⟨n,hn,hn'⟩ := hscale r hr hsmall
      let cells : List (Fin d → Bool) → Set (Fin d → ℝ) := fun p ↦ f '' region p
      have hhit (p : List (Fin d → Bool)) :
          (U j ∩ region p).Nonempty ↔ (ball j.1 r ∩ cells p).Nonempty := by
        constructor
        · rintro ⟨x,hx,hy⟩
          exact ⟨f x,hx,mem_image_of_mem f hy⟩
        · rintro ⟨_,hx,y,hy,rfl⟩
          exact ⟨y,hx,hy⟩
      refine ⟨n,?_⟩
      simp only [hhit]
      apply Q.levelCost_ball_le cells (fun p ↦ by rintro x ⟨y,hy,rfl⟩; exact hy)
        (fun p ↦ D p ^ (s:ℝ)) n _ _ hn
      intro p hp
      apply ENNReal.rpow_le_rpow _ s.coe_nonneg
      apply ENNReal.ofReal_le_ofReal
      simpa only [FrostmanCube.descend_side,hp] using hn'
    · refine ⟨0,?_⟩
      rw [frostmanLevelCost]
      split_ifs
      · have hb : D [] ^ (s:ℝ) ≤ ENNReal.ofReal (2*r) ^ (s:ℝ) :=
          ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal (by
            change Q.side ≤ 2*r
            linarith [lt_of_not_ge hsmall])) s.coe_nonneg
        refine hb.trans ?_
        change _ ≤ (7 ^ d : ℕ) * ENNReal.ofReal (2*r) ^ (s:ℝ)
        conv_lhs => rw [← one_mul (ENNReal.ofReal (2*r) ^ (s:ℝ))]
        exact mul_le_mul_right' (by exact_mod_cast (Nat.one_le_pow d 7 (by decide))) _
      · exact zero_le _
  obtain ⟨a,ha,_,ν,hν⟩ := exists_probabilityMeasure_of_tree_level_cost []
    region FrostmanCube.children D (fun _ ↦ ENNReal.ofReal_lt_top)
    hd hcov hsub hdiam hcell U B (fun _ ↦ isOpen_ball.preimage hf) hlevel
  let μ := (ν : Measure E).map f
  have hm : μ univ = 1 := by rw [Measure.map_apply hf.measurable MeasurableSet.univ, preimage_univ, measure_univ]
  refine ⟨⟨μ,⟨hm⟩⟩,?_,?_⟩
  · change μ Eᶜ = 0
    rw [Measure.map_apply hf.measurable hE.isClosed.measurableSet.compl]
    have he : f ⁻¹' Eᶜ = ∅ := eq_empty_iff_forall_not_mem.mpr fun x hx ↦ hx x.property
    rw [he, measure_empty]
  · apply FrostmanBound.of_open_ball (C := (a⁻¹).toReal * (7 ^ d : ℕ) * 2 ^ (s:ℝ))
      (by positivity)
    intro x r hr
    change μ (ball x r) ≤ _
    rw [Measure.map_apply hf.measurable isOpen_ball.measurableSet]
    refine (hν (x,⟨r,hr⟩)).trans_eq ?_
    change a⁻¹ * ((7 ^ d : ℕ) * ENNReal.ofReal (2*r) ^ (s:ℝ)) = _
    rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) s.coe_nonneg,
      Real.mul_rpow (by norm_num : 0 ≤ (2:ℝ)) hr.le,
      ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity : 0 ≤ ((7 ^ d : ℕ) : ℝ)),
      ← ENNReal.ofReal_toReal (ENNReal.inv_ne_top.mpr ha.ne'),
      ← ENNReal.ofReal_mul ENNReal.toReal_nonneg]
    congr 1
    rw [ENNReal.toReal_ofReal ENNReal.toReal_nonneg]
    ring

/-- Every compact subset of finite real coordinate space of dimension
strictly above `s` carries a probability with the `s` Frostman bound. -/
theorem exists_frostman_probability_compact_coordinate {d : ℕ} {E : Set (Fin d → ℝ)}
    (hE : IsCompact E) {s : ℝ≥0} (hs : ↑s < dimH E) :
    ∃ μ : ProbabilityMeasure (Fin d → ℝ),
      (μ : Measure (Fin d → ℝ)) Eᶜ = 0 ∧ FrostmanBound (μ : Measure (Fin d → ℝ)) s := by
  obtain ⟨K,hK⟩ := hE.exists_bound_of_continuousOn continuous_id.continuousOn
  let L := |K| + 1
  let Q : FrostmanCube d := ⟨fun _ ↦ -L,2*L,by dsimp [L]; positivity⟩
  have hQ : E ⊆ Q.carrier := by
    intro x hx i
    have hxi : |x i| ≤ K := (by
      simpa only [Real.norm_eq_abs] using norm_le_pi_norm x i : |x i| ≤ ‖x‖).trans (hK x hx)
    obtain ⟨hl,hu⟩ := abs_le.mp hxi
    change -L ≤ x i ∧ x i < -L + 2*L
    dsimp [L]
    constructor <;> linarith [le_abs_self K]
  apply exists_frostman_probability_of_grid hE hs Q hQ
  intro r hr hle
  obtain ⟨n,hn,hn'⟩ := Q.exists_dyadic_side hr hle
  exact ⟨n,hn,hn'.le⟩

end Falconer
