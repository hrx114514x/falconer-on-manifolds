import Falconer.ActualSuffixLinearization
import Falconer.TranslatedBinCollision

/-! The local suffix collision estimate on the original full
restricted endpoint product. Fix the two first endpoints, use
the frozen witness projection with arbitrary translation, then
integrate those first endpoints by Tonelli. No density is needed. -/
open Set MeasureTheory
open scoped ENNReal
namespace Falconer
noncomputable section
open TranslatedBinCollision

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

/-- For one pair of fixed first endpoints, actual distance
linearization errors merely enlarge the translated projection
tolerance by twice the fixed Taylor constant. -/
theorem suffix_fixed_first_collision
    (ν : Measure Y) [IsFiniteMeasure ν] (p D₁ D₂ : Y → ℝ)
    (hp : Measurable p) {a₁ a₂ ε C B : ℝ}
    (hε : 0 < ε) (hC : 0 ≤ C) (hB : 0 ≤ B)
    (h₁ : ∀ y, |D₁ y-(a₁-p y)| ≤ B*ε)
    (h₂ : ∀ y, |D₂ y-(a₂-p y)| ≤ B*ε) :
    (ν.prod ν) {z : Y × Y | |D₁ z.1-D₂ z.2| ≤ C*ε} ≤
      ((2*⌈C+2*B⌉+3).toNat:ℝ≥0∞) *
        (ν.prod ν) (Prod.map p p ⁻¹' collision ε 1 0) := by
  let T := Prod.map p p ⁻¹' collision ε (C+2*B) (a₁-a₂)
  have hsub : {z : Y × Y | |D₁ z.1-D₂ z.2| ≤ C*ε} ⊆ T := by
    intro z hz
    exact suffix_collision_translated hε.le hC hB (h₁ z.1) (h₂ z.2) hz
  have H := collision_pushforward_bound (a := a₁-a₂) hε (show 0 ≤ C+2*B by positivity)
    ν ν p p hp hp
  refine (measure_mono hsub).trans ?_
  unfold T
  refine H.trans_eq ?_
  rw [← ENNReal.rpow_add_of_nonneg (1/2:ℝ) (1/2:ℝ) (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (0:ℝ) ≤ 1/2)]
  norm_num

/-- Full two-endpoint product collision bound. The translation
depends on the first endpoint pair but the self-collision of
the single projected second law is uniform. This is the local
suffix inequality before grouping coarse center-distance bins. -/
theorem suffix_full_product_collision
    (μ : Measure X) (ν : Measure Y) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (D : X × Y → ℝ) (hD : Measurable D)
    (a : X → ℝ) (p : Y → ℝ) (hp : Measurable p)
    {ε C B : ℝ} (hε : 0 < ε) (hC : 0 ≤ C) (hB : 0 ≤ B)
    (hlin : ∀ x y, |D (x,y)-(a x-p y)| ≤ B*ε) :
    ((μ.prod μ).prod (ν.prod ν))
      {z : (X × X) × (Y × Y) | |D (z.1.1,z.2.1)-D (z.1.2,z.2.2)| ≤ C*ε} ≤
      ((2*⌈C+2*B⌉+3).toNat:ℝ≥0∞) * (μ Set.univ)^2 *
        (ν.prod ν) (Prod.map p p ⁻¹' collision ε 1 0) := by
  let S : Set ((X × X) × (Y × Y)) :=
    {z | |D (z.1.1,z.2.1)-D (z.1.2,z.2.2)| ≤ C*ε}
  have hm : Measurable (fun z : (X × X) × (Y × Y) =>
      |D (z.1.1,z.2.1)-D (z.1.2,z.2.2)|) :=
    ((hD.comp (measurable_fst.fst.prodMk measurable_snd.fst)).sub
      (hD.comp (measurable_fst.snd.prodMk measurable_snd.snd))).abs
  have hS : MeasurableSet S := measurableSet_le hm measurable_const
  let K := ((2*⌈C+2*B⌉+3).toNat:ℝ≥0∞) *
    (ν.prod ν) (Prod.map p p ⁻¹' collision ε 1 0)
  rw [Measure.prod_apply hS]
  calc
    _ ≤ ∫⁻ z : X × X, K ∂(μ.prod μ) := by
      apply lintegral_mono
      intro z
      exact suffix_fixed_first_collision ν p (fun y => D (z.1,y)) (fun y => D (z.2,y))
        hp hε hC hB (hlin z.1) (hlin z.2)
    _ = _ := by
      rw [lintegral_const,← univ_prod_univ,Measure.prod_prod]
      simp [K,pow_two,mul_assoc,mul_left_comm,mul_comm]

end
end Falconer
