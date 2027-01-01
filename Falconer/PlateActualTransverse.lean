import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Projection
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic

/-! Uniform first and second log jet bounds give the frozen transverse
map bounds with the actual normal projection and fixed output rows.
No smooth choice of a moving frame is involved. -/
open Set Metric
open scoped ContDiff InnerProductSpace
namespace Falconer
noncomputable section
variable {E F G Z : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]

def plateActualSpatialD (Log : E × E → E) (p : E × E) : E →L[ℝ] E :=
  (fderiv ℝ Log p).comp (ContinuousLinearMap.inr ℝ E E)

theorem plateActualSpatialD_deriv (Log : E × E → E) {U : Set (E × E)}
    (hU : IsOpen U) (hL : ContDiffOn ℝ ∞ Log U) {x y : E} (h : (x,y) ∈ U) :
    HasFDerivAt (fun z => Log (x,z)) (plateActualSpatialD Log (x,y)) y := by
  have hi : HasFDerivAt (fun z : E => (x,z)) (ContinuousLinearMap.inr ℝ E E) y :=
    hasFDerivAt_prodMk_right (𝕜 := ℝ) x y
  exact ((hL.contDiffAt (hU.mem_nhds h)).differentiableAt (by simp)).hasFDerivAt.comp y hi

/-- The uniform compact second derivative bound controls the spatial
log derivative as a function of the actual pin and target. -/
theorem plateActualSpatialD_lipschitz (Log : E × E → E) {U K : Set (E × E)}
    (hU : IsOpen U) (hL : ContDiffOn ℝ ∞ Log U)
    (hK : IsCompact K) (hcK : Convex ℝ K) (hsub : K ⊆ U) :
    ∃ C ≥ (0:ℝ), ∀ p ∈ K, ∀ q ∈ K,
      ‖plateActualSpatialD Log p - plateActualSpatialD Log q‖ ≤ C*‖p-q‖ := by
  let L := (ContinuousLinearMap.compL ℝ E (E × E) E).flip (ContinuousLinearMap.inr ℝ E E)
  have hD : ContDiffOn ℝ ∞ (plateActualSpatialD Log) U :=
    L.contDiff.comp_contDiffOn (hL.fderiv_of_isOpen hU (by simp))
  obtain ⟨B,hB⟩ := hK.exists_bound_of_continuousOn
    ((hD.continuousOn_fderiv_of_isOpen hU (by simp)).mono hsub)
  refine ⟨max 0 B,le_max_left _ _,fun p hp q hq => ?_⟩
  exact hcK.norm_image_sub_le_of_norm_fderiv_le
    (fun z hz => ((hD.contDiffAt (hU.mem_nhds (hsub hz))).differentiableAt (by simp)))
    (fun z hz => (hB z hz).trans (le_max_right _ _)) hq hp

/-- Uniform first derivative controls the actual band function, including
changes in pin and target, for every normal plane. -/
theorem plateActualBand_lipschitz [FiniteDimensional ℝ E]
    (Log : E × E → E) {U K : Set (E × E)}
    (hU : IsOpen U) (hL : ContDiffOn ℝ ∞ Log U)
    (hK : IsCompact K) (hcK : Convex ℝ K) (hsub : K ⊆ U) :
    ∃ C ≥ (0:ℝ), ∀ H : Submodule ℝ E, ∀ p ∈ K, ∀ q ∈ K,
      |‖Hᗮ.orthogonalProjection (Log p)‖ - ‖Hᗮ.orthogonalProjection (Log q)‖| ≤ C*‖p-q‖ := by
  obtain ⟨B,hB⟩ := hK.exists_bound_of_continuousOn
    ((hL.continuousOn_fderiv_of_isOpen hU (by simp)).mono hsub)
  refine ⟨max 0 B,le_max_left _ _,fun H p hp q hq => ?_⟩
  calc
    _ ≤ ‖Hᗮ.orthogonalProjection (Log (p)) - Hᗮ.orthogonalProjection (Log q)‖ :=
      abs_norm_sub_norm_le _ _
    _ = ‖Hᗮ.orthogonalProjection (Log p - Log q)‖ := by rw [map_sub]
    _ ≤ ‖Log p - Log q‖ := (ContinuousLinearMap.le_opNorm _ _).trans
      (by simpa using mul_le_mul_of_nonneg_right (Submodule.orthogonalProjection_norm_le Hᗮ) (norm_nonneg (Log p - Log q)))
    _ ≤ _ := hcK.norm_image_sub_le_of_norm_fderiv_le
      (fun z hz => ((hL.contDiffAt (hU.mem_nhds (hsub hz))).differentiableAt (by simp)))
      (fun z hz => (hB z hz).trans (le_max_right _ _)) hq hp

/-- Freeze the actual projected logarithm derivative at a target anchor.
For a convex target neighbourhood of radius h, the error between
arbitrary point differences and the frozen linear image is O(h). -/
theorem plateActualFrozen_log_error (Log : E × E → E) {U K : Set (E × E)}
    (hU : IsOpen U) (hL : ContDiffOn ℝ ∞ Log U)
    (hK : IsCompact K) (hcK : Convex ℝ K) (hsub : K ⊆ U) :
    ∃ C ≥ (0:ℝ), ∀ (x y₀ : E) (V : Set E) (h : ℝ),
      Convex ℝ V → (x,y₀) ∈ K → (∀ y ∈ V, (x,y) ∈ K) →
      V ⊆ closedBall y₀ h →
      ∀ y ∈ V, ∀ z ∈ V,
        ‖Log (x,y)-Log (x,z)-plateActualSpatialD Log (x,y₀) (y-z)‖ ≤ C*h*‖y-z‖ := by
  obtain ⟨C,hC,hLip⟩ := plateActualSpatialD_lipschitz Log hU hL hK hcK hsub
  refine ⟨C,hC,fun x y₀ V h hv h0 hdom hball y hy z hz => ?_⟩
  apply hv.norm_image_sub_le_of_norm_hasFDerivWithin_le'
    (fun w hw => (plateActualSpatialD_deriv Log hU hL (hsub (hdom w hw))).hasFDerivWithinAt) ?_ hz hy
  intro w hw
  have hh := hLip (x,w) (hdom w hw) (x,y₀) h0
  simp only [Prod.mk_sub_mk,sub_self,Prod.norm_def,norm_zero,max_eq_right (norm_nonneg _)] at hh
  exact hh.trans (mul_le_mul_of_nonneg_left (by simpa [dist_eq_norm] using mem_closedBall.mp (hball hw)) hC)

/-- An arbitrary fixed output selection after normal projection incurs
only its operator norm, and a linear auxiliary input block has zero
Taylor error. This is exactly the frozen-row nonlinear error, with all
choices independent of points in the ball. -/
theorem plateActualFrozen_pair_error (Log : E × E → E) {U K : Set (E × E)}
    (hU : IsOpen U) (hL : ContDiffOn ℝ ∞ Log U)
    (hK : IsCompact K) (hcK : Convex ℝ K) (hsub : K ⊆ U) :
    ∃ C ≥ (0:ℝ), ∀ (x x' y₀ : E) (V : Set E) (h : ℝ),
      Convex ℝ V → (x,y₀) ∈ K → (x',y₀) ∈ K →
      (∀ y ∈ V, (x,y) ∈ K ∧ (x',y) ∈ K) → V ⊆ closedBall y₀ h →
      ∀ (B : E →L[ℝ] F) (B' : E →L[ℝ] G) (Z₀ : E →L[ℝ] Z),
      ∀ y ∈ V, ∀ z ∈ V,
      let f := fun y => (B (Log (x,y)),B' (Log (x',y)), Z₀ y)
      let A := (B.comp (plateActualSpatialD Log (x,y₀))).prod
        ((B'.comp (plateActualSpatialD Log (x',y₀))).prod Z₀)
      ‖f y-f z-A (y-z)‖ ≤ max ‖B‖ ‖B'‖ * (C*h*‖y-z‖) := by
  obtain ⟨C,hC,hErr⟩ := plateActualFrozen_log_error Log hU hL hK hcK hsub
  refine ⟨C,hC,fun x x' y₀ V h hv hx hx' hdom hb B B' Z₀ y hy z hz => ?_⟩
  have h1 := hErr x y₀ V h hv hx (fun w hw => (hdom w hw).1) hb y hy z hz
  have h2 := hErr x' y₀ V h hv hx' (fun w hw => (hdom w hw).2) hb y hy z hz
  dsimp
  simp only [Prod.mk_sub_mk,ContinuousLinearMap.prod_apply,ContinuousLinearMap.comp_apply,
    ← map_sub,sub_self,Prod.norm_def,norm_zero,max_eq_left (norm_nonneg _)]
  apply max_le
  · exact (ContinuousLinearMap.le_opNorm _ _).trans
      ((mul_le_mul_of_nonneg_left h1 (norm_nonneg B)).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) ((norm_nonneg _).trans h1)))
  · exact (ContinuousLinearMap.le_opNorm _ _).trans
      ((mul_le_mul_of_nonneg_left h2 (norm_nonneg B')).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) ((norm_nonneg _).trans h2)))

/-- A unit normal to the actual tangent kernel is realized by one fixed
linear output functional on the actual normal projected Log. The
functional uses the inverse derivative frozen at the anchor, with no
choice of a smoothly varying normal frame. -/
theorem plateActualFrozen_normal_row [FiniteDimensional ℝ E]
    (H : Submodule ℝ E) (T : E ≃L[ℝ] E) (n : E)
    (hn : ‖n‖ = 1)
    (hperp : n ∈ (LinearMap.ker (Hᗮ.orthogonalProjection.comp
      T.toContinuousLinearMap).toLinearMap)ᗮ) :
    ∃ B : E →L[ℝ] ℝ, ‖B‖ ≤ ‖T.symm.toContinuousLinearMap‖ ∧
      ∀ v : E, B (T v) = ⟪n,v⟫_ℝ := by
  let Q := Hᗮ.subtypeL.comp Hᗮ.orthogonalProjection
  let B := (innerSL ℝ n).comp (T.symm.toContinuousLinearMap.comp Q)
  have hQ : ‖Q‖ ≤ 1 := by
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (by nlinarith [Submodule.norm_subtypeL_le Hᗮ, Submodule.orthogonalProjection_norm_le Hᗮ,
        norm_nonneg Hᗮ.orthogonalProjection, norm_nonneg Hᗮ.subtypeL])
  refine ⟨B,?_,fun v => ?_⟩
  · calc
      ‖B‖ ≤ ‖innerSL ℝ n‖ * ‖T.symm.toContinuousLinearMap.comp Q‖ :=
        ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ ‖T.symm.toContinuousLinearMap‖ := by
        rw [innerSL_apply_norm,hn,one_mul]
        exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
          (by simpa using mul_le_mul_of_nonneg_left hQ (norm_nonneg T.symm.toContinuousLinearMap))
  · have hk : v - T.symm (Q (T v)) ∈ LinearMap.ker
          (Hᗮ.orthogonalProjection.comp T.toContinuousLinearMap).toLinearMap := by
      change Hᗮ.orthogonalProjection (T (v-T.symm (Q (T v)))) = 0
      rw [map_sub,T.apply_symm_apply]
      simp [Q]
    have hi := (Submodule.mem_orthogonal' _ _).mp hperp _ hk
    rw [inner_sub_right,sub_eq_zero] at hi
    exact hi.symm

/-- A lower bound for the frozen block gives a lower bound for its
nonlinear map throughout a ball, if the pairwise Taylor error is at
most half that lower bound. -/
theorem plateActualFrozen_distance_lower (f : E → F) (A : E →L[ℝ] F)
    (V : Set E) {m : ℝ} (hm : 0 < m)
    (hA : ∀ v : E, m*‖v‖ ≤ ‖A v‖)
    (hErr : ∀ y ∈ V, ∀ z ∈ V, ‖f y-f z-A (y-z)‖ ≤ m/2*‖y-z‖) :
    ∀ y ∈ V, ∀ z ∈ V, m/2*dist y z ≤ dist (f y) (f z) := by
  intro y hy z hz
  rw [dist_eq_norm,dist_eq_norm]
  have h := norm_sub_le (f y-f z) (f y-f z-A (y-z))
  rw [show f y-f z-(f y-f z-A (y-z)) = A (y-z) by abel] at h
  linarith [hA (y-z),hErr y hy z hz]


end
end Falconer
