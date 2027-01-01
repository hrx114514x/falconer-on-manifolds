import Falconer.SmoothPatchDirectionActual
import Mathlib.Analysis.Calculus.MeanValue

/-! Transfer the inverse-Lipschitz bound in patch coordinates to
distances between the actual ambient points. The support remains a
subset of the original image, with no measure moved to chart variables. -/
open Set Metric
open scoped ContDiff
namespace Falconer
set_option linter.unusedSectionVars false
variable {E V : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- Direct quantitative transfer through one Lipschitz parametrization. -/
theorem smoothPatch_ambient_inverse_of_chart
    (ψ : V → E) (f : E → E) (K : Set V) (S : Set E)
    {m C : ℝ} (hm : 0 < m) (hC : 0 < C)
    (hψ : ∀ u ∈ K, ∀ v ∈ K, dist (ψ u) (ψ v) ≤ C*dist u v)
    (hInv : ∀ u ∈ K, ∀ v ∈ K, m*‖v-u‖ ≤ ‖f (ψ v)-f (ψ u)‖)
    (hS : S ⊆ ψ '' K) :
    ∀ y ∈ S, ∀ z ∈ S, dist y z ≤ (C/m)*dist (f y) (f z) := by
  intro y hy z hz
  obtain ⟨u,hu,rfl⟩ := hS hy
  obtain ⟨v,hv,rfl⟩ := hS hz
  have hb := hInv v hv u hu
  rw [←dist_eq_norm,←dist_eq_norm] at hb
  have huv : dist u v ≤ dist (f (ψ u)) (f (ψ v))/m :=
    (le_div_iff₀ hm).mpr (by simpa [mul_comm] using hb)
  calc
    _ ≤ C*dist u v := hψ u hu v hv
    _ ≤ C*(dist (f (ψ u)) (f (ψ v))/m) := mul_le_mul_of_nonneg_left huv hC.le
    _ = _ := by ring

/-- An actual smooth chart satisfies one derivative bound on a smaller
closed ball, hence the ambient inverse inequality on its image. Both
sides may then be restricted without changing the constant. -/
theorem smoothPatch_transverse_ambient_inverse
    {G : E → E →L[ℝ] E} {Log : E × E → E} {S : Set (E × E)}
    (hS : IsOpen S) (hπ : ContDiffOn ℝ ∞ (smoothPatchMetricDirection G Log) S)
    (ψ : V → E) (x₀ : E) (u₀ : V) (R : ℝ) (hR : 0 < R)
    (hψ : ContDiffOn ℝ ∞ ψ (ball u₀ R))
    (hmap : ∀ x ∈ ball x₀ R, ∀ u ∈ ball u₀ R, (x,ψ u) ∈ S)
    (w : E) (T : Submodule ℝ E) (hw : w ∉ T)
    (hker : LinearMap.ker (fderiv ℝ (fun z => smoothPatchMetricDirection G Log (x₀,z))
      (ψ u₀)).toLinearMap = ℝ ∙ w)
    (hC : Function.Injective (fderiv ℝ ψ u₀))
    (hCT : ∀ v, fderiv ℝ ψ u₀ v ∈ T) :
    ∃ δ : ℝ, 0 < δ ∧ δ < R ∧ ∃ L : ℝ, 0 < L ∧
      ∀ x : E, x ∈ closedBall x₀ δ → ∀ y : E, y ∈ ψ '' closedBall u₀ δ →
        ∀ z : E, z ∈ ψ '' closedBall u₀ δ →
          dist y z ≤ L * dist (smoothPatchMetricDirection (E := E) G Log (x,y))
            (smoothPatchMetricDirection (E := E) G Log (x,z)) := by
  obtain ⟨a,m,ha,haR,hm,hInv⟩ :=
    smoothPatch_metricDirection_chart_inverse hS hπ ψ x₀ u₀ R hR hψ hmap w T hw hker hC hCT
  let δ := a/2
  have hδ : 0 < δ := half_pos ha
  have hδa : δ < a := half_lt_self ha
  have hδR : δ < R := hδa.trans_le haR
  have hsub : closedBall u₀ δ ⊆ ball u₀ R := closedBall_subset_ball hδR
  obtain ⟨C,hCb⟩ := (isCompact_closedBall u₀ δ).exists_bound_of_continuousOn
    ((hψ.continuousOn_fderiv_of_isOpen isOpen_ball (by simp)).mono hsub)
  let C' := max 1 C
  have hC' : 0 < C' := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hLip : ∀ u ∈ closedBall u₀ δ, ∀ v ∈ closedBall u₀ δ,
      dist (ψ u) (ψ v) ≤ C'*dist u v := by
    intro u hu v hv
    rw [dist_eq_norm,dist_eq_norm]
    exact (convex_closedBall u₀ δ).norm_image_sub_le_of_norm_fderiv_le
      (fun p hp => ((hψ.contDiffAt (isOpen_ball.mem_nhds (hsub hp))).differentiableAt (by simp)))
      (fun p hp => (hCb p hp).trans (le_max_right _ _)) hv hu
  refine ⟨δ,hδ,hδR,C'/m,div_pos hC' hm,fun x hx => ?_⟩
  exact smoothPatch_ambient_inverse_of_chart ψ (fun y => smoothPatchMetricDirection G Log (x,y))
    (closedBall u₀ δ) (ψ '' closedBall u₀ δ) hm hC' hLip
    (fun u hu v hv => hInv x (closedBall_subset_ball hδa hx)
      u (closedBall_subset_ball hδa hu) v (closedBall_subset_ball hδa hv))
    (Subset.rfl)

end Falconer
