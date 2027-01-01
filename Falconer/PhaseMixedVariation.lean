import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic

/-! Rectangular variation of a common phase or its ambient angular
gradient. Both uses retain the spatial difference before bounding angular
variation, which is essential at a small cell scale. -/

namespace Falconer

open Set Metric
open scoped Convex

/-- Two segment mean-value estimates, first on the spatial derivative in
the parameter, then on the difference in the spatial variable.
No commutation of derivatives and no convexity of an annulus is needed. -/
theorem norm_rectangular_difference_le_of_mixed_deriv
    {X P V : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    (F : X → P → V) (D : X → P → X →L[ℝ] V)
    (H : X → P → P →L[ℝ] (X →L[ℝ] V))
    (x y : X) (p q : P) (M : ℝ)
    (hD : ∀ z ∈ segment ℝ x y, ∀ η ∈ segment ℝ p q,
      HasFDerivAt (fun w => F w η) (D z η) z)
    (hH : ∀ z ∈ segment ℝ x y, ∀ η ∈ segment ℝ p q,
      HasFDerivAt (D z) (H z η) η)
    (hM : ∀ z ∈ segment ℝ x y, ∀ η ∈ segment ℝ p q, ‖H z η‖ ≤ M) :
    ‖(F y q - F x q) - (F y p - F x p)‖ ≤ M * ‖y - x‖ * ‖q - p‖ := by
  have hdiff : ∀ z ∈ segment ℝ x y, ‖D z q - D z p‖ ≤ M * ‖q - p‖ := by
    intro z hz
    exact (convex_segment (𝕜 := ℝ) p q).norm_image_sub_le_of_norm_hasFDerivWithin_le
      (fun η hη => (hH z hz η hη).hasFDerivWithinAt) (hM z hz)
      (left_mem_segment ℝ p q) (right_mem_segment ℝ p q)
  have hsp := (convex_segment (𝕜 := ℝ) x y).norm_image_sub_le_of_norm_hasFDerivWithin_le
    (f := fun z => F z q - F z p) (f' := fun z => D z q - D z p)
    (fun z hz => ((hD z hz q (right_mem_segment ℝ p q)).sub
      (hD z hz p (left_mem_segment ℝ p q))).hasFDerivWithinAt)
    hdiff (left_mem_segment ℝ x y) (right_mem_segment ℝ x y)
  convert hsp using 1
  · change ‖(F y q - F x q) - (F y p - F x p)‖ =
        ‖(F y q - F y p) - (F x q - F x p)‖
    congr 1
    abel
  · ring

/-- A chord contained in a small ball around a unit cap center stays
in a fixed annulus. This proves the derivative domain can include the
entire chord even though the annulus itself is not convex. -/
theorem cap_chord_norm_bounds
    {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {p q : P} (hp : ‖p‖ = 1) (hq : ‖q‖ = 1)
    (hδ : ‖q - p‖ ≤ 1 / 4) {η : P} (hη : η ∈ segment ℝ p q) :
    3 / 4 ≤ ‖η‖ ∧ ‖η‖ ≤ 1 := by
  have hball : η ∈ closedBall p (1 / 4) :=
    (convex_closedBall p (1 / 4)).segment_subset
      (mem_closedBall_self (by norm_num))
      (by simpa only [mem_closedBall, dist_eq_norm] using hδ) hη
  have hηp : ‖η - p‖ ≤ (1 : ℝ) / 4 := by
    simpa only [mem_closedBall, dist_eq_norm] using hball
  have hu : η ∈ closedBall (0 : P) 1 :=
    (convex_closedBall (0 : P) 1).segment_subset
      (by simp only [mem_closedBall, dist_zero_right, hp, le_rfl])
      (by simp only [mem_closedBall, dist_zero_right, hq, le_rfl]) hη
  refine ⟨?_, by simpa only [mem_closedBall, dist_zero_right] using hu⟩
  have hv := norm_sub_norm_le p η
  rw [hp, norm_sub_rev] at hv
  linarith

/-- A common annular extension supplies cap transfer for any two
nearby directions. This is used for both the scalar phase and the vector
representing its angular derivative. Derivatives need only be established
in the annulus containing the segment, not on all ambient parameters. -/
theorem norm_cap_difference_variation_le
    {X P V : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    (F : X → P → V) (x y : X) (p q : P) (M : ℝ)
    (hp : ‖p‖ = 1) (hq : ‖q‖ = 1) (hδ : ‖q - p‖ ≤ 1 / 4)
    (hD : ∀ z ∈ segment ℝ x y, ∀ η : P, 1 / 2 < ‖η‖ → ‖η‖ < 3 / 2 →
      DifferentiableAt ℝ (fun w => F w η) z)
    (hH : ∀ z ∈ segment ℝ x y, ∀ η : P, 1 / 2 < ‖η‖ → ‖η‖ < 3 / 2 →
      DifferentiableAt ℝ (fun b => fderiv ℝ (fun w => F w b) z) η)
    (hM : ∀ z ∈ segment ℝ x y, ∀ η : P, 1 / 2 < ‖η‖ → ‖η‖ < 3 / 2 →
      ‖fderiv ℝ (fun b => fderiv ℝ (fun w => F w b) z) η‖ ≤ M) :
    ‖(F y q - F x q) - (F y p - F x p)‖ ≤ M * ‖y - x‖ * ‖q - p‖ := by
  have ha : ∀ η ∈ segment ℝ p q, 1 / 2 < ‖η‖ ∧ ‖η‖ < 3 / 2 := by
    intro η hη
    obtain ⟨hlo, hhi⟩ := cap_chord_norm_bounds hp hq hδ hη
    constructor <;> linarith
  apply norm_rectangular_difference_le_of_mixed_deriv F
    (fun z η => fderiv ℝ (fun w => F w η) z)
    (fun z η => fderiv ℝ (fun b => fderiv ℝ (fun w => F w b) z) η)
  · intro z hz η hη
    exact (hD z hz η (ha η hη).1 (ha η hη).2).hasFDerivAt
  · intro z hz η hη
    exact (hH z hz η (ha η hη).1 (ha η hη).2).hasFDerivAt
  · intro z hz η hη
    exact hM z hz η (ha η hη).1 (ha η hη).2

/-- If a fixed angular jet is spatially differentiable with a uniform
derivative bound, its difference at two spatial points has the right
cell-size gain. No estimate of each jet by a separate constant is needed. -/
theorem norm_angular_jet_difference_le
    {X V : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {x y : X} (J : X → V) (DJ : X → X →L[ℝ] V) (C : ℝ)
    (hd : ∀ z ∈ segment ℝ x y, HasFDerivAt J (DJ z) z)
    (hb : ∀ z ∈ segment ℝ x y, ‖DJ z‖ ≤ C) :
    ‖J y - J x‖ ≤ C * ‖y - x‖ :=
  (convex_segment (𝕜 := ℝ) x y).norm_image_sub_le_of_norm_hasFDerivWithin_le
    (fun z hz => (hd z hz).hasFDerivWithinAt) hb
    (left_mem_segment ℝ x y) (right_mem_segment ℝ x y)

end Falconer
