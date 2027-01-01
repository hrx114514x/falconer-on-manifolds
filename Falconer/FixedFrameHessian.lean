import Falconer.GnomonicFlatHessian
import Falconer.GnomonicCapCoordinates
import Falconer.FiberGradientJets

open Set Metric
open scoped InnerProductSpace ContDiff
namespace Falconer

variable {E V : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]

noncomputable def fixedFrameGradient (q : V) (T : E →ₗᵢ[ℝ] V) (θ : V) (z : E) : E :=
  (InnerProductSpace.toDual ℝ E).symm (fderiv ℝ (fun u => ⟪θ,gnomonicChart q T u⟫_ℝ) z)

theorem fixedFrameGradient_contDiff (q : V) (T : E →ₗᵢ[ℝ] V) :
    ContDiff ℝ ∞ (fun w : V × E => fixedFrameGradient q T w.1 w.2) := by
  let F : V × E → ℝ := fun w => ⟪w.1, gnomonicChart q T w.2⟫_ℝ
  have hF : ContDiff ℝ ∞ F := (contDiff_inner (𝕜 := ℝ)).comp (contDiff_fst.prodMk ((gnomonicChart_contDiff q T).comp contDiff_snd))
  have he : (fun w : V × E => fixedFrameGradient q T w.1 w.2) = fiberGradient F :=
    funext fun w => (fiberGradient_eq_slice ((hF.differentiable (by simp)) w)).symm
  rw [he, ← contDiffOn_univ]
  exact contDiffOn_fiberGradient isOpen_univ hF.contDiffOn

/-- A fixed chart keeps the strict flat Hessian budget on the same compact
coordinate cap as the displacement direction moves near its pole. -/
theorem exists_fixedFrame_hessian_direction_patch [ProperSpace E]
    (q : V) (T : E →ₗᵢ[ℝ] V) (hq : ‖q‖ = 1)
    (horth : ∀ u, ⟪q,T u⟫_ℝ = 0) {η : ℝ} (hη : 0 < η) :
    ∃ ρ > (0 : ℝ), ∃ W : Set V, IsOpen W ∧ q ∈ W ∧
      ∀ θ ∈ W, ∀ z ∈ closedBall (0 : E) ρ,
        ‖fderiv ℝ (fixedFrameGradient q T θ) z + ContinuousLinearMap.id ℝ E‖ < η := by
  obtain ⟨ρ,hρ,hflat⟩ := exists_gnomonicFlatGradient_hessian_cap (E := E) (half_pos hη)
  let G := fun w : V × E => fixedFrameGradient q T w.1 w.2
  let J := ContinuousLinearMap.inr ℝ V E
  let D := (ContinuousLinearMap.compL ℝ E (V × E) E).flip J
  have hG : ContDiff ℝ ∞ G := fixedFrameGradient_contDiff q T
  have hD : Continuous (fun w => D (fderiv ℝ G w)) :=
    D.continuous.comp (hG.continuous_fderiv (by simp))
  have he (w : V × E) : fderiv ℝ (fixedFrameGradient q T w.1) w.2 = D (fderiv ℝ G w) := by
    rcases w with ⟨θ,z⟩
    have hd : HasFDerivAt G (fderiv ℝ G (θ,z)) (θ,z) :=
      ((hG.differentiable (by simp)) (θ,z)).hasFDerivAt
    change fderiv ℝ (G ∘ fun x => (θ,x)) z =
      (fderiv ℝ G (θ,z)).comp (ContinuousLinearMap.inr ℝ V E)
    exact (hd.comp z (hasFDerivAt_prodMk_right (𝕜 := ℝ) θ z)).fderiv
  have hcenter : fixedFrameGradient q T q = gnomonicFlatGradient :=
    funext (gnomonicPole_inner_gradient q T hq horth)
  let F : V × E → ℝ := fun w => ‖D (fderiv ℝ G w) + ContinuousLinearMap.id ℝ E‖
  have hS : IsOpen (F ⁻¹' Iio η) := isOpen_Iio.preimage (hD.add continuous_const).norm
  have hsub : ({q} : Set V) ×ˢ closedBall (0 : E) ρ ⊆ F ⁻¹' Iio η := by
    rintro ⟨θ,z⟩ h
    have hθ : θ = q := h.1
    have hz := h.2
    subst θ
    change ‖D (fderiv ℝ G (q,z)) + ContinuousLinearMap.id ℝ E‖ < η
    rw [← he (q,z), hcenter]
    exact lt_trans (hflat z hz) (half_lt_self hη)
  obtain ⟨W,Z,hW,_,hqW,hZ,hWZ⟩ :=
    generalized_tube_lemma isCompact_singleton (isCompact_closedBall _ _) hS hsub
  refine ⟨ρ,hρ,W,hW,hqW (mem_singleton q),fun θ hθ z hz => ?_⟩
  rw [he (θ,z)]
  exact hWZ ⟨hθ,hZ hz⟩

/-- If the direction and angular cap move less than a fixed chordal margin,
the full cap stays in the interior of the same gnomonic coordinate ball. -/
theorem fixedFrame_coord_of_moving_chord
    (q : V) (T : E →ₗᵢ[ℝ] V) (hq : ‖q‖ = 1)
    (horth : ∀ u, ⟪q,T u⟫_ℝ = 0)
    (honto : ∀ v : V, ⟪q,v⟫_ℝ = 0 → ∃ u, T u = v)
    {θ w : V} (hw : ‖w‖ = 1) {a b R : ℝ}
    (hθ : ‖θ-q‖ ≤ a) (hcap : ‖w-θ‖ ≤ b)
    (hsize : a+b ≤ 1/2) (hmargin : (8/7 : ℝ)*(a+b) < R) :
    ∃ z ∈ ball (0 : E) R, gnomonicChart q T z = w := by
  have h : ‖w-q‖ ≤ b+a := by
    rw [show w-q = (w-θ)+(θ-q) by abel]
    exact (norm_add_le _ _).trans (add_le_add hcap hθ)
  rw [add_comm b a] at h
  obtain ⟨z,hz,hR⟩ := exists_gnomonicCoord_of_chord q T hq horth honto hw hsize h
  exact ⟨z,by simpa only [mem_ball,dist_zero_right] using hR.trans_lt hmargin,hz⟩

/-- Shrink both the direction patch and its moving angular cap so that
all angular points are covered by one fixed strict-Hessian chart. -/
theorem exists_fixedFrame_hessian_and_chord_patch [ProperSpace E]
    (q : V) (T : E →ₗᵢ[ℝ] V) (hq : ‖q‖ = 1)
    (horth : ∀ u, ⟪q,T u⟫_ℝ = 0)
    (honto : ∀ v : V, ⟪q,v⟫_ℝ = 0 → ∃ u, T u = v)
    {η : ℝ} (hη : 0 < η) :
    ∃ R > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ θ ∈ ball q δ,
      (∀ z ∈ closedBall (0 : E) R,
        ‖fderiv ℝ (fixedFrameGradient q T θ) z + ContinuousLinearMap.id ℝ E‖ < η) ∧
      (∀ w : V, ‖w‖ = 1 → ‖w-θ‖ ≤ δ → ∃ z ∈ ball (0 : E) R, gnomonicChart q T z = w) := by
  obtain ⟨R,hR,W,hW,hqW,hout⟩ := exists_fixedFrame_hessian_direction_patch q T hq horth hη
  obtain ⟨a,ha,haW⟩ := Metric.isOpen_iff.mp hW q hqW
  let δ := min a (min (1/4 : ℝ) (R/4))
  have hδ : 0 < δ := lt_min ha (lt_min (by norm_num) (by positivity))
  have hδa : δ ≤ a := min_le_left _ _
  have hδ₁ : δ ≤ (1/4 : ℝ) := (min_le_right _ _).trans (min_le_left _ _)
  have hδR : δ ≤ R/4 := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨R,hR,δ,hδ,fun θ hθ => ⟨hout θ (haW (ball_subset_ball hδa hθ)),?_⟩⟩
  intro w hw hw'
  have ht : ‖θ-q‖ ≤ δ := by simpa only [dist_eq_norm] using (mem_ball.mp hθ).le
  exact fixedFrame_coord_of_moving_chord q T hq horth honto hw ht hw'
    (by linarith) (by linarith)

end Falconer
