import Falconer.SmoothPatchRank
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.MeasureTheory.Measure.MeasureSpace
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! A uniformly invertible transverse patch chart is obtained by freezing
the angular derivative at an anchor. The mean value estimate controls the
difference from a single linear map on a convex coordinate ball; a
pointwise positive singular value alone is insufficient. -/

open Set
namespace Falconer

variable {P E F : Type*} [PseudoMetricSpace P]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A fixed lower singular bound survives a uniformly small derivative
perturbation throughout a convex source. -/
theorem smoothPatch_frozen_lower (s : Set E) (hs : Convex ℝ s)
    (f : E → F) (D : E → E →L[ℝ] F) (A : E →L[ℝ] F)
    (m : ℝ) (hA : ∀ v, m * ‖v‖ ≤ ‖A v‖)
    (hder : ∀ y ∈ s, HasFDerivWithinAt f (D y) s y)
    (hclose : ∀ y ∈ s, ‖D y - A‖ ≤ m / 2)
    (u v : E) (hu : u ∈ s) (hv : v ∈ s) :
    (m / 2) * ‖v - u‖ ≤ ‖f v - f u‖ := by
  have h := hs.norm_image_sub_le_of_norm_hasFDerivWithin_le' hder hclose hu hv
  have htriangle := norm_sub_le (f v - f u) (f v - f u - A (v - u))
  have heq : f v - f u - (f v - f u - A (v - u)) = A (v - u) := by abel
  rw [heq] at htriangle
  have hlow := hA (v-u)
  linarith

/-- An injective derivative on a finite-dimensional coordinate space
has a strictly positive lower singular bound. -/
theorem smoothPatch_injective_lower [FiniteDimensional ℝ E]
    (A : E →L[ℝ] F) (hA : Function.Injective A) :
    ∃ m : ℝ, 0 < m ∧ ∀ v, m * ‖v‖ ≤ ‖A v‖ := by
  obtain ⟨K, hK, hanti⟩ := (A.toLinearMap.injective_iff_antilipschitz).mp hA
  refine ⟨(K : ℝ)⁻¹, inv_pos.mpr (by exact_mod_cast hK), ?_⟩
  intro v
  have h := hanti.mul_le_dist v 0
  simpa [dist_eq_norm] using h

/-- The same quantitative lower Lipschitz bound works for all base
points near the anchor. The derivative is jointly continuous only at
the anchor; it need not be globally continuous. -/
theorem smoothPatch_uniform_inverse_lipschitz [FiniteDimensional ℝ E]
    (f : P → E → F) (D : P × E → E →L[ℝ] F)
    (p₀ : P) (y₀ : E) (R : ℝ) (hR : 0 < R)
    (hcont : ContinuousAt D (p₀, y₀))
    (hinj : Function.Injective (D (p₀, y₀)))
    (hder : ∀ p ∈ Metric.ball p₀ R, ∀ y ∈ Metric.ball y₀ R,
      HasFDerivAt (f p) (D (p, y)) y) :
    ∃ δ m : ℝ, 0 < δ ∧ δ ≤ R ∧ 0 < m ∧
      ∀ p ∈ Metric.ball p₀ δ, ∀ u ∈ Metric.ball y₀ δ,
        ∀ v ∈ Metric.ball y₀ δ, m * ‖v - u‖ ≤ ‖f p v - f p u‖ := by
  obtain ⟨m, hm, hA⟩ := smoothPatch_injective_lower (D (p₀, y₀)) hinj
  obtain ⟨e, he, hclose⟩ := Metric.continuousAt_iff.mp hcont (m/2) (by positivity)
  let δ := min R e
  have hδ : 0 < δ := lt_min hR he
  have hδR : δ ≤ R := min_le_left _ _
  have hδe : δ ≤ e := min_le_right _ _
  refine ⟨δ, m/2, hδ, hδR, by positivity, ?_⟩
  intro p hp u hu v hv
  apply smoothPatch_frozen_lower (Metric.ball y₀ δ) (convex_ball y₀ δ)
      (f p) (fun y => D (p,y)) (D (p₀,y₀)) m hA _ _ u v hu hv
  · intro y hy
    exact (hder p (Metric.ball_subset_ball hδR hp) y
      (Metric.ball_subset_ball hδR hy)).hasFDerivWithinAt
  · intro y hy
    have hpd : dist p p₀ < e := (Metric.mem_ball.mp hp).trans_le hδe
    have hyd : dist y y₀ < e := (Metric.mem_ball.mp hy).trans_le hδe
    have hpair : dist (p,y) (p₀,y₀) < e := by rw [Prod.dist_eq]; exact max_lt hpd hyd
    exact le_of_lt (by simpa only [dist_eq_norm] using hclose hpair)

omit [NormedSpace ℝ E] [NormedSpace ℝ F] in
/-- For any cap centre, all preimages on a coordinate patch fit in
one ball about any chosen preimage. No measurable selection or
assumption that the cap centre belongs to the image is used. -/
theorem smoothPatch_cap_preimage_ball (f : E → F) (s : Set E) (m : ℝ) (hm : 0 < m)
    (hlo : ∀ u ∈ s, ∀ v ∈ s, m * ‖v-u‖ ≤ ‖f v-f u‖)
    (center : F) (r : ℝ) (u : E) (hu : u ∈ s)
    (hucap : f u ∈ Metric.closedBall center r) :
    s ∩ f ⁻¹' Metric.closedBall center r ⊆ Metric.closedBall u (2*r/m) := by
  intro v hv
  have hvd := Metric.mem_closedBall.mp hv.2
  have hud := Metric.mem_closedBall.mp hucap
  have hdist := dist_triangle (f v) center (f u)
  rw [dist_comm center (f u)] at hdist
  have hlow := hlo u hu v hv.1
  rw [← dist_eq_norm, ← dist_eq_norm] at hlow
  apply Metric.mem_closedBall.mpr
  apply (le_div_iff₀ hm).2
  rw [mul_comm]
  linarith

/-- The restricted angular derivative is injective in patch coordinates
when the coordinate derivative lands in the transverse tangent plane. -/
theorem smoothPatch_chart_derivative_injective
    {V : Type*} [AddCommGroup V] [Module ℝ V]
    (A : V →ₗ[ℝ] F) (w : V) (hker : LinearMap.ker A = ℝ ∙ w)
    (T : Submodule ℝ V) (hw : w ∉ T)
    (C : E →ₗ[ℝ] V) (hC : Function.Injective C)
    (hCT : ∀ u, C u ∈ T) :
    Function.Injective (A.comp C) := by
  intro u v huv
  have hT : (⟨C u, hCT u⟩ : T) = ⟨C v, hCT v⟩ :=
    smoothPatch_transverse_injective A w hker T hw huv
  exact hC (congrArg Subtype.val hT)

/-- Combining transverse rank with the frozen estimate yields a
uniform inverse bound in actual patch coordinates. -/
theorem smoothPatch_transverse_chart_inverse [FiniteDimensional ℝ E]
    {V : Type*} [AddCommGroup V] [Module ℝ V]
    (f : P → E → F) (D : P × E → E →L[ℝ] F)
    (p₀ : P) (y₀ : E) (R : ℝ) (hR : 0 < R)
    (hcont : ContinuousAt D (p₀,y₀))
    (A : V →ₗ[ℝ] F) (w : V) (hker : LinearMap.ker A = ℝ ∙ w)
    (T : Submodule ℝ V) (hw : w ∉ T)
    (C : E →ₗ[ℝ] V) (hC : Function.Injective C)
    (hCT : ∀ u, C u ∈ T)
    (hident : (D (p₀,y₀)).toLinearMap = A.comp C)
    (hder : ∀ p ∈ Metric.ball p₀ R, ∀ y ∈ Metric.ball y₀ R,
      HasFDerivAt (f p) (D (p,y)) y) :
    ∃ δ m : ℝ, 0 < δ ∧ δ ≤ R ∧ 0 < m ∧
      ∀ p ∈ Metric.ball p₀ δ, ∀ u ∈ Metric.ball y₀ δ,
        ∀ v ∈ Metric.ball y₀ δ, m * ‖v-u‖ ≤ ‖f p v-f p u‖ := by
  apply smoothPatch_uniform_inverse_lipschitz f D p₀ y₀ R hR hcont _ hder
  change Function.Injective (D (p₀,y₀)).toLinearMap
  rw [hident]
  exact smoothPatch_chart_derivative_injective A w hker T hw C hC hCT

open MeasureTheory
open scoped ENNReal NNReal

omit [NormedSpace ℝ E] [NormedSpace ℝ F] in
/-- A Lipschitz parameterization sends the entire angular cap
preimage into one ambient ball, paying only the original Frostman
bound, not requiring a new Frostman measure on parameter space. -/
theorem smoothPatch_original_cap_measure
    {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    (μ : Measure X) (ψ : E → X) (f : E → F) (s : Set E)
    (m : ℝ) (hm : 0 < m) (L : ℝ≥0) (hL : 0 < L)
    (hψ : LipschitzOnWith L ψ s)
    (hlo : ∀ u ∈ s, ∀ v ∈ s, m * ‖v-u‖ ≤ ‖f v-f u‖)
    (K t : ℝ) (center : F) (r : ℝ) (hr : 0 < r)
    (hF : ∀ x : X, ∀ a : ℝ, 0 < a →
      μ (Metric.closedBall x a) ≤ ENNReal.ofReal (K*a^t)) :
    μ (ψ '' (s ∩ f ⁻¹' Metric.closedBall center r)) ≤
      ENNReal.ofReal (K*((L:ℝ)*(2*r/m))^t) := by
  let B := s ∩ f ⁻¹' Metric.closedBall center r
  change μ (ψ '' B) ≤ _
  by_cases hB : B.Nonempty
  · obtain ⟨u, hu⟩ := hB
    have hpre := smoothPatch_cap_preimage_ball f s m hm hlo center r u hu.1 hu.2
    have hsubset : ψ '' B ⊆ Metric.closedBall (ψ u) ((L:ℝ)*(2*r/m)) := by
      rintro _ ⟨v, hv, rfl⟩
      exact Metric.mem_closedBall.mpr ((hψ.dist_le_mul v hv.1 u hu.1).trans
        (mul_le_mul_of_nonneg_left (Metric.mem_closedBall.mp (hpre hv)) (by positivity)))
    exact (measure_mono hsubset).trans (hF _ _ (by positivity))
  · rw [Set.not_nonempty_iff_eq_empty.mp hB, Set.image_empty, measure_empty]
    exact zero_le _

end Falconer
