import Falconer.ActualCriticalValue
import Falconer.AngularExtrema

open Set Metric Filter
open scoped ContDiff InnerProductSpace Topology
namespace Falconer

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E]

/-- The two signed extrema of the actual common angular phase represent the
coordinate C¹ path infimum. No intrinsic manifold distance is asserted. -/
theorem exists_actual_coordinate_angular_extrema {G : E → E →L[ℝ] E} {U : Set E}
    (hU : IsOpen U) (hG : ContDiffOn ℝ ∞ G U)
    (hp : ∀ x ∈ U, ∀ v ≠ 0, 0 < ⟪G x v,v⟫_ℝ)
    (hsym : ∀ x ∈ U, ∀ v w, ⟪G x v,w⟫_ℝ = ⟪G x w,v⟫_ℝ)
    (h0 : (0:E) ∈ U) (hG0 : G 0 = ContinuousLinearMap.id ℝ E)
    (hnz : ∃ u : E, ‖u‖ ≠ 0) :
    ∃ r > (0:ℝ), ∃ Φ : E × E → ℝ,
      ContDiffOn ℝ ∞ Φ ({q : E | 1/2 < ‖q‖ ∧ ‖q‖ < 2} ×ˢ ball (0:E) (9*r)) ∧
      ∀ x ∈ closedBall (0:E) r, ∀ y ∈ closedBall (0:E) r,
        let D := sInf (coordinateCompetitorCost '' (univ : Set (CoordinateCompetitor G x y)))
        let f := fun q ↦ Φ (q,y) - Φ (q,x)
        ∃ w : E, ‖w‖ = 1 ∧ f w = D ∧ f (-w) = -D ∧
          ∀ q : E, ‖q‖ = 1 → -D ≤ f q ∧ f q ≤ D := by
  let O : Set E := {q | 1/2 < ‖q‖ ∧ ‖q‖ < 2}
  let C : Set E := closedBall (0:E) 2 ∩ {q | 1/2 ≤ ‖q‖}
  have hO : IsOpen O := (isOpen_lt continuous_const continuous_norm).inter
    (isOpen_lt continuous_norm continuous_const)
  have hC : IsCompact C := (isCompact_closedBall _ _).inter_right
    (isClosed_le continuous_const continuous_norm)
  have hC₀ : ∀ q ∈ C, q ≠ 0 := by
    rintro q ⟨_,hq⟩ rfl
    change (1/2 : ℝ) ≤ ‖(0:E)‖ at hq
    norm_num at hq
  have hOC : O ⊆ C := fun q ⟨h₁,h₂⟩ =>
    ⟨mem_closedBall.mpr (by simpa only [dist_zero_right] using h₂.le),h₁.le⟩
  obtain ⟨r,hr,Φ,hΦ,hinv,hodd,hcrit⟩ :=
    exists_actual_coordinate_critical_phase hU hG hp hsym h0 hG0 hC hC₀ hO hOC hnz
  refine ⟨r,hr,Φ,hΦ,?_⟩
  intro x hx y hy
  dsimp only
  have hsmall : closedBall (0:E) r ⊆ ball 0 (9*r) := closedBall_subset_ball (by linarith)
  have hx' := hsmall hx
  have hy' := hsmall hy
  let f : E → ℝ := fun q ↦ Φ (q,y) - Φ (q,x)
  have hf : ContDiffOn ℝ ∞ f O := by
    apply ContDiffOn.sub
    · exact hΦ.comp (contDiff_id.prodMk contDiff_const).contDiffOn (fun q hq ↦ ⟨hq, hy'⟩)
    · exact hΦ.comp (contDiff_id.prodMk contDiff_const).contDiffOn (fun q hq ↦ ⟨hq, hx'⟩)
  have hsO (q : E) (hq : ‖q‖ = 1) : q ∈ O := by
    change (1/2 < ‖q‖ ∧ ‖q‖ < 2)
    norm_num [hq]
  have hunit (q : E) (hq : ‖q‖ ≠ 0) : ‖radialNormalize q‖ = 1 := by
    change ‖(‖q‖⁻¹ : ℝ) • q‖ = 1
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ hq]
  have hnunit (q : E) (hq : ‖q‖ = 1) : radialNormalize q = q := by
    change (‖q‖⁻¹ : ℝ) • q = q
    rw [hq, inv_one, one_smul]
  obtain ⟨u, hu⟩ := hnz
  refine exists_angular_signed_extrema f _ (radialNormalize u) (hunit u hu)
    (hf.continuousOn.mono (fun q hq ↦ hsO q hq)) ?_ ?_ (fderiv ℝ f) ?_ ?_
  · intro q hq
    have hneg := hsO (-q) (by simpa only [norm_neg] using hq)
    dsimp [f]
    rw [hodd q y (hsO q hq) hneg hy', hodd q x (hsO q hq) hneg hx']
    ring
  · intro w hw
    filter_upwards [hO.mem_nhds (hsO w hw)] with q hq
    have hq' := hunit q (norm_ne_zero_iff.mpr (hC₀ q (hOC hq)))
    have heq := hnunit (radialNormalize q) hq'
    change f q = f (radialNormalize q)
    dsimp [f]
    rw [hinv q (radialNormalize q) y hq (hsO _ hq') hy' heq,
      hinv q (radialNormalize q) x hq (hsO _ hq') hx' heq]
  · intro q hq
    exact (hf.differentiableOn (by simp) q (hsO q hq)).differentiableAt
      (hO.mem_nhds (hsO q hq)) |>.hasFDerivAt
  · intro q hq hd
    exact (hcrit q (hsO q hq) hq x hx y hy hd).symm

end Falconer
