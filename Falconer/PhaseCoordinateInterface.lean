import Falconer.AnnularPhaseGradient
import Falconer.AngularSlice
import Falconer.FlatPhaseMap

namespace Falconer
open scoped InnerProductSpace

variable {V E : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The Euclidean flat comparison is exactly the scalar phase and ambient
angular gradient of the same radial extension at each unit pole. -/
theorem flat_phase_pair_eq (e : V) (he : ‖e‖ = 1) (z : V) :
    (⟪z,radialNormalize e⟫_ℝ, (InnerProductSpace.toDual ℝ V).symm
      (fderiv ℝ (fun q => ⟪z,radialNormalize q⟫_ℝ) e)) = flatPhaseMap e z := by
  have h : radialNormalize e = e := by simp [radialNormalize, he]
  rw [flatPhaseMap_apply, flat_radial_phase_gradient he, h]

/-- The selected-axis derivative at the cap center is the contraction of
the ambient phase gradient against the embedded chosen axis. -/
theorem hasDerivAt_phase_gnomonic_axis_gradient (e : V) (T : E →ₗᵢ[ℝ] V) (v : E)
    {f : V → ℝ} (hf : DifferentiableAt ℝ f e) :
    HasDerivAt (fun t : ℝ => f (gnomonicChart e T (t • v)))
      ⟪(InnerProductSpace.toDual ℝ V).symm (fderiv ℝ f e),T v⟫_ℝ 0 := by
  rw [InnerProductSpace.toDual_symm_apply]
  have hzero : gnomonicChart e T ((0 : ℝ) • v) = e := by simp [gnomonicChart]
  have h : HasFDerivAt f (fderiv ℝ f e) (gnomonicChart e T ((0 : ℝ) • v)) := by
    rw [hzero]
    exact hf.hasFDerivAt
  exact h.comp_hasDerivAt 0 (hasDerivAt_gnomonic_axis_zero e T v)

end Falconer
