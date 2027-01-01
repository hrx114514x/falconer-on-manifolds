import Falconer.RenKakeyaPairVolume

/-! The two-linear Kakeya bound is elementary and fully proved here.
The parallel case has zero wedge weight, and in the nonparallel
case the actual intersection volume costs precisely the reciprocal
of the wedge. -/
namespace Falconer
noncomputable section
open Set MeasureTheory Metric
open scoped ENNReal RealInnerProductSpace BigOperators
open Classical

variable {d : ℕ}

/-- In any ambient dimension the wedge-weighted intersection volume
of two unit cylinders is bounded by one fixed dimensional constant. -/
theorem renKakeyaPair_weighted_volume
    (a w : Fin 2 → RenKakeyaSpace d) (hw : ∀ i, ‖w i‖ = 1) :
    renKakeyaWedge w * volume (⋂ i, renAnchorTube (w i) (a i) 1) ≤
      (8:ℝ≥0∞)*(4:ℝ≥0∞)^d := by
  let U := ⋂ i, renAnchorTube (w i) (a i) 1
  let Ω := ‖renPerpendicular (w 1) (w 0)‖
  have hΩ : 0 ≤ Ω := norm_nonneg _
  change renKakeyaWedge w * volume U ≤ _
  rw [renKakeyaWedge_two_eq w hw]
  change ENNReal.ofReal Ω * volume U ≤ _
  by_cases hzero : Ω = 0
  · simp [hzero]
  by_cases hU : U.Nonempty
  · obtain ⟨p,hp⟩ := hU
    have hΩp : 0 < Ω := lt_of_le_of_ne hΩ (Ne.symm hzero)
    have hvol := renKakeyaPair_box_volume (w 0) p (hw 0) Ω hΩp U
      (fun x hx => (le_div_iff₀ hΩp).mpr
        (renKakeyaPair_axial_bound (w 0) (w 1) (x-p) (hw 0) (hw 1)
          (renAnchorTube_pair_normal _ _ _ _ (mem_iInter.mp hx 0) (mem_iInter.mp hp 0))
          (renAnchorTube_pair_normal _ _ _ _ (mem_iInter.mp hx 1) (mem_iInter.mp hp 1))))
      (fun x hx => renAnchorTube_pair_normal _ _ _ _ (mem_iInter.mp hx 0) (mem_iInter.mp hp 0))
    calc
      _ ≤ ENNReal.ofReal Ω*(ENNReal.ofReal (8/Ω)*(4:ℝ≥0∞)^d) :=
        mul_le_mul_left' hvol _
      _ = _ := by
        rw [← mul_assoc,← ENNReal.ofReal_mul hΩ]
        have he : Ω*(8/Ω) = 8 := by field_simp
        rw [he]
        norm_num
  · rw [Set.not_nonempty_iff_eq_empty.mp hU,measure_empty,mul_zero]
    exact bot_le

theorem renKakeyaTuples_two_card {ι : Type} [Fintype ι] (T : Fin 2 → Finset ι) :
    (renKakeyaTuples T).card ≤ (T 0).card*(T 1).card := by
  let f := fun g : Fin 2 → ι => (g 0,g 1)
  have hf : Function.Injective f := by
    intro g h he
    funext i
    refine Fin.cases ?_ (fun k => ?_) i
    · exact congrArg Prod.fst he
    · have hk : k = 0 := Subsingleton.elim _ _
      subst k
      exact congrArg Prod.snd he
  rw [← Finset.card_image_of_injective _ hf,← Finset.card_product]
  apply Finset.card_le_card
  intro p hp
  obtain ⟨g,hg,rfl⟩ := Finset.mem_image.mp hp
  exact Finset.mem_product.mpr ⟨(mem_renKakeyaTuples T g).mp hg 0,(mem_renKakeyaTuples T g).mp hg 1⟩

/-- Full unit-cylinder Carbery–Valdimarsson inequality in the
two-family case. This is a theorem, not an additional assumption. -/
theorem renCarberyValdimarsson_two (d : ℕ) :
    renCarberyValdimarssonUnitBound d 2 ((8:ℝ≥0∞)*(4:ℝ≥0∞)^d) := by
  intro ι hι T a w hw
  have hpow : renKakeyaExponent 2 = 1 := by norm_num [renKakeyaExponent]
  simp only [renKakeyaExpression,hpow,ENNReal.rpow_one,renKakeyaSum]
  rw [lintegral_finset_sum _ (fun f _ =>
    measurable_const.indicator (renKakeyaTupleTube_measurable a w 1 f))]
  calc
    _ ≤ ∑ _f ∈ renKakeyaTuples T, ((8:ℝ≥0∞)*(4:ℝ≥0∞)^d) := by
      apply Finset.sum_le_sum
      intro f _
      rw [lintegral_indicator_const (renKakeyaTupleTube_measurable a w 1 f)]
      exact renKakeyaPair_weighted_volume (fun i => a (f i)) (fun i => w (f i)) (fun i => hw (f i))
    _ = ((renKakeyaTuples T).card:ℝ≥0∞)*((8:ℝ≥0∞)*(4:ℝ≥0∞)^d) := by simp
    _ ≤ _ := by
      rw [Fin.prod_univ_two,mul_comm ((renKakeyaTuples T).card:ℝ≥0∞)]
      apply mul_le_mul_left'
      exact_mod_cast renKakeyaTuples_two_card T

end
end Falconer
