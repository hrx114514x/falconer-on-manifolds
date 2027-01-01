import Falconer.SmoothPatchDirectionActual
import Falconer.SmoothPatchMixedCollar
import Falconer.RadialEuclideanTwoCap
import Falconer.SmoothPatchMetricEuclideanTransfer
import Falconer.ActualIntrinsicRay
import Mathlib.Topology.MetricSpace.Thickening

open Set Filter Metric MeasureTheory
open scoped Topology ContDiff InnerProductSpace ENNReal
namespace Falconer

/-- A C¹ map on an open neighborhood of a compact set is uniformly
Lipschitz on that set, even when the compact set is a sphere rather
than a convex body. Near pairs use its thickening, far pairs its
bounded values. -/
theorem smoothPatch_compact_open_lipschitz
    {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    (K U : Set V) (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U)
    (f : V → W) (hf : ContDiffOn ℝ 1 f U) :
    ∃ L > 0, ∀ x ∈ K, ∀ y ∈ K, dist (f x) (f y) ≤ L * dist x y := by
  obtain ⟨r,hr,hrU⟩ := hK.exists_cthickening_subset_open hU hKU
  have hRc := hK.cthickening (r := r)
  obtain ⟨M,hM⟩ := hRc.exists_bound_of_continuousOn
    ((hf.continuousOn_fderiv_of_isOpen hU le_rfl).mono hrU)
  obtain ⟨B,hB⟩ := hK.exists_bound_of_continuousOn (hf.continuousOn.mono hKU)
  let L := max (max 1 M) (2*(max 1 B)/r)
  have hL : 0 < L := zero_lt_one.trans_le ((le_max_left _ _).trans (le_max_left _ _))
  refine ⟨L,hL,?_⟩
  intro x hx y hy
  by_cases hxy : dist x y ≤ r
  · have hball : closedBall x r ⊆ cthickening r K :=
      (closedBall_subset_cthickening_singleton _ _).trans (cthickening_subset_of_subset _ (singleton_subset_iff.mpr hx))
    have hU' := hball.trans hrU
    have hb (z : V) (hz : z ∈ closedBall x r) : ‖fderiv ℝ f z‖ ≤ L :=
      (hM z (hball hz)).trans ((le_max_right _ _).trans (le_max_left _ _))
    have hder (z : V) (hz : z ∈ closedBall x r) :
      HasFDerivWithinAt f (fderiv ℝ f z) (closedBall x r) z :=
      ((hf.contDiffAt (hU.mem_nhds (hU' hz))).differentiableAt le_rfl).hasFDerivAt.hasFDerivWithinAt
    have H := (convex_closedBall x r).norm_image_sub_le_of_norm_hasFDerivWithin_le hder hb
      (mem_closedBall_self hr.le) (mem_closedBall.mpr (by rwa [dist_comm]))
    simpa [dist_eq_norm,dist_comm,norm_sub_rev] using H
  · have hxB := (hB x hx).trans (le_max_right 1 B)
    have hyB := (hB y hy).trans (le_max_right 1 B)
    calc
      _ ≤ ‖f x‖+‖f y‖ := by rw [dist_eq_norm]; exact norm_sub_le _ _
      _ ≤ 2*(max 1 B) := by linarith
      _ ≤ (2*(max 1 B)/r)*dist x y := by
        rw [div_mul_eq_mul_div]
        apply (le_div_iff₀ hr).2
        exact mul_le_mul_of_nonneg_left (le_of_lt (lt_of_not_ge hxy)) (by positivity)
      _ ≤ L*dist x y := mul_le_mul_of_nonneg_right (le_max_right _ _) dist_nonneg

section Velocity
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E] [MeasurableSpace E]

/-- The true common-parameter velocity is recovered from the spatial
derivative of the actual phase using the metric inverse. -/
noncomputable def smoothPatchEikonalVelocity
    (G : E → E →L[ℝ] E) (Φ : E × E → ℝ) (p : E × E) : E :=
  (G p.2).inverse ((InnerProductSpace.toDual ℝ E).symm
    (fderiv ℝ (fun x => Φ (p.1,x)) p.2))

theorem smoothPatch_eikonal_velocity_smooth
    (G : E → E →L[ℝ] E) (Φ : E × E → ℝ)
    (O U : Set E) (hO : IsOpen O) (hU : IsOpen U)
    (hG : ContDiffOn ℝ ∞ G U) (hp : ∀ x ∈ U, ∀ v ≠ 0, 0 < ⟪G x v,v⟫_ℝ)
    (hΦ : ContDiffOn ℝ ∞ Φ (O ×ˢ U)) :
    ContDiffOn ℝ ∞ (smoothPatchEikonalVelocity G Φ) (O ×ˢ U) := by
  have hD := smoothPatch_partial_right_smooth Φ (hO.prod hU) hΦ
  unfold smoothPatchEikonalVelocity
  apply ((contDiffOn_coordinateMetric_inverse hG hp).comp contDiff_snd.contDiffOn (fun _ hp => hp.2)).clm_apply
  exact (InnerProductSpace.toDual ℝ E).symm.toContinuousLinearEquiv.contDiff.comp_contDiffOn hD

theorem smoothPatch_eikonal_velocity_of_covector
    (G : E → E →L[ℝ] E) (Φ : E × E → ℝ)
    (q x v : E) (hp : ∀ w ≠ 0, 0 < ⟪G x w,w⟫_ℝ)
    (h : fderiv ℝ (fun z => Φ (q,z)) x = innerSL ℝ (G x v)) :
    smoothPatchEikonalVelocity G Φ (q,x) = v := by
  unfold smoothPatchEikonalVelocity
  rw [h]
  have he : (InnerProductSpace.toDual ℝ E).symm (innerSL ℝ (G x v)) = G x v := by
    apply (InnerProductSpace.toDual ℝ E).injective
    rw [(InnerProductSpace.toDual ℝ E).apply_symm_apply]
    ext w
    simp [InnerProductSpace.toDual_apply]
  rw [he]
  exact metric_inverse_left (G x) hp v

/-- A uniform compact sphere bound for the actual parameter→velocity
map; this derives both the derivative and the Lipschitz constant from
the joint phase and metric, without a chosen angular chart. -/
theorem smoothPatch_eikonal_velocity_uniform
    (G : E → E →L[ℝ] E) (Φ : E × E → ℝ)
    (O U K : Set E) (hO : IsOpen O) (hU : IsOpen U)
    (hK : IsCompact K) (hKU : K ⊆ U)
    (hOunit : ∀ q : E, ‖q‖ = 1 → q ∈ O)
    (hG : ContDiffOn ℝ ∞ G U) (hp : ∀ x ∈ U, ∀ v ≠ 0, 0 < ⟪G x v,v⟫_ℝ)
    (hΦ : ContDiffOn ℝ ∞ Φ (O ×ˢ U)) :
    ∃ L > 0, ∀ x ∈ K, ∀ q q' : E, ‖q‖ = 1 → ‖q'‖ = 1 →
      dist (smoothPatchEikonalVelocity G Φ (q,x)) (smoothPatchEikonalVelocity G Φ (q',x)) ≤
      L*dist q q' := by
  let S := sphere (0:E) 1
  have hS : S ⊆ O := fun q hq => hOunit q (by simpa [S,mem_sphere,dist_zero_right] using hq)
  obtain ⟨L,hL,hLip⟩ := smoothPatch_compact_open_lipschitz (S ×ˢ K) (O ×ˢ U)
    ((isCompact_sphere _ _).prod hK) (hO.prod hU) (Set.prod_mono hS hKU)
    (smoothPatchEikonalVelocity G Φ)
    ((smoothPatch_eikonal_velocity_smooth G Φ O U hO hU hG hp hΦ).of_le (by simp))
  refine ⟨L,hL,?_⟩
  intro x hx q q' hq hq'
  have hqS : q ∈ S := by simp [S,mem_sphere,dist_zero_right,hq]
  have hqS' : q' ∈ S := by simp [S,mem_sphere,dist_zero_right,hq']
  have h := hLip (q,x) ⟨hqS,hx⟩ (q',x) ⟨hqS',hx⟩
  simpa [Prod.dist_eq,max_eq_left dist_nonneg] using h

end Velocity
end Falconer
