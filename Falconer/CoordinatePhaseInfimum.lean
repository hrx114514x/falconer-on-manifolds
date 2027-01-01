import Falconer.CoordinateMetricCalibration

/-! Exact signed-phase calibration against the infimum of coordinate C¹
competitors. The global manifold admissible path space is a separate bridge. -/
open Set Metric MeasureTheory
open scoped InnerProductSpace
namespace Falconer

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

structure CoordinateCompetitor (G : E → E →L[ℝ] E) (x y : E) where
  curve : ℝ → E
  velocity : ℝ → E
  start : curve 0 = x
  finish : curve 1 = y
  continuous_curve : ContinuousOn curve (Icc 0 1)
  continuous_velocity : ContinuousOn velocity (Icc 0 1)
  derivative : ∀ t ∈ Ioo 0 1, HasDerivAt curve (velocity t) t
  integrable_speed : IntervalIntegrable (fun t ↦ coordinateMetricSpeed G (curve t) (velocity t)) volume 0 1

noncomputable def coordinateCompetitorCost {G : E → E →L[ℝ] E} {x y : E}
    (c : CoordinateCompetitor G x y) : ℝ :=
  ∫ t in (0:ℝ)..1, coordinateMetricSpeed G (c.curve t) (c.velocity t)

theorem coordinateMetricPhase_infimum_eq_signed_gap
    {G : E → E →L[ℝ] E} {T : E → E} {φ : E → ℝ}
    {R r m : ℝ} (hm : 0 ≤ m)
    (hG : ContinuousOn G (closedBall (0:E) R))
    (hT : ContinuousOn T (closedBall (0:E) R))
    (hφ : ∀ x ∈ closedBall (0:E) R, HasFDerivAt φ (innerSL ℝ (G x (T x))) x)
    (hpos : ∀ x ∈ closedBall (0:E) R, ∀ v ≠ 0, 0 < ⟪G x v,v⟫_ℝ)
    (hsym : ∀ x ∈ closedBall (0:E) R, ∀ v w, ⟪G x v,w⟫_ℝ = ⟪G x w,v⟫_ℝ)
    (hunit : ∀ x ∈ closedBall (0:E) R, ⟪G x (T x),T x⟫_ℝ = 1)
    (hmetric : ∀ x ∈ closedBall (0:E) R, ∀ v, m*‖v‖ ≤ coordinateMetricSpeed G x v)
    {c V : ℝ → E} {I : Set ℝ} (hI : Convex ℝ I) {a b : ℝ} (ha : a ∈ I) (hb : b ∈ I)
    (hflow : ∀ t ∈ I, HasDerivAt c (V t) t ∧ DifferentiableAt ℝ V t ∧
      ⟪G (c t) (V t),V t⟫_ℝ = 1)
    (hstart : c a ∈ ball (0:E) R) (hstart' : ‖c a‖ ≤ r)
    (hmargin : |b-a| ≤ m*(R-r)) (hφa : φ (c a) = a) (hφb : φ (c b) = b) :
    sInf (coordinateCompetitorCost '' (univ : Set (CoordinateCompetitor G (c a) (c b)))) = |b-a| := by
  obtain ⟨γ,v,hγ0,hγ1,_,hγ,hv,hd,hi,hlen⟩ :=
    exists_coordinateMetricRay_segment (U := univ) hI ha hb (fun t ht ↦ ⟨mem_univ _,hflow t ht⟩)
  refine phase_path_cost_infimum coordinateCompetitorCost (b-a) ?_
    ⟨γ,v,hγ0,hγ1,hγ,hv,fun t ht ↦ hd t (Ioo_subset_Icc_self ht),hi⟩ hlen
  intro p
  have h : |φ (p.curve 1) - φ (p.curve 0)| = |b-a| := by
    rw [p.start,p.finish,hφa,hφb]
  have h' := coordinateMetricPhase_lower_bound_with_exit hm hG hT hφ hpos hsym hunit hmetric
    zero_le_one p.continuous_curve p.continuous_velocity p.derivative (p.start.symm ▸ hstart)
    (p.start.symm ▸ hstart') p.integrable_speed (h.symm ▸ hmargin)
  simpa only [h,coordinateCompetitorCost] using h'

end Falconer
