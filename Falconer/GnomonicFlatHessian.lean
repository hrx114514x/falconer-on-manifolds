import Falconer.GnomonicJets
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Tactic

open scoped InnerProductSpace ContDiff Topology
open Set Metric
namespace Falconer

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

noncomputable def gnomonicFlatScalar (u : E) : ℝ :=
  (Real.sqrt (1 + ‖u‖^2))⁻¹

noncomputable def gnomonicFlatGradient (u : E) : E :=
  (-(gnomonicFlatScalar u)^3) • u

theorem gnomonicFlatScalar_contDiff : ContDiff ℝ ∞ (gnomonicFlatScalar : E → ℝ) := by
  have hq : ContDiff ℝ ∞ (fun u : E => 1 + ‖u‖^2) :=
    contDiff_const.add (contDiff_norm_sq ℝ)
  exact (hq.sqrt (fun u => by positivity)).inv
    (fun u => (Real.sqrt_pos.2 (by positivity)).ne')

theorem gnomonicFlatGradient_contDiff : ContDiff ℝ ∞ (gnomonicFlatGradient : E → E) :=
  ((gnomonicFlatScalar_contDiff.pow 3).neg).smul contDiff_id

theorem hasFDerivAt_gnomonicFlatScalar (u : E) :
    HasFDerivAt gnomonicFlatScalar (innerSL ℝ (gnomonicFlatGradient u)) u := by
  have hq := (hasStrictFDerivAt_norm_sq u).hasFDerivAt.const_add (1:ℝ)
  have hp : 0 < 1 + ‖u‖^2 := by positivity
  have hd := (hasDerivAt_inv (Real.sqrt_pos.2 hp).ne').comp_hasFDerivAt u (hq.sqrt hp.ne')
  convert hd using 1
  ext v
  simp [gnomonicFlatGradient, gnomonicFlatScalar, real_inner_smul_left]
  have hz : Real.sqrt (1 + ‖u‖^2) ≠ 0 := (Real.sqrt_pos.2 hp).ne'
  generalize √(1 + ‖u‖^2) = s at hz ⊢
  field_simp [hz]; ring

theorem hasFDerivAt_gnomonicFlatGradient_zero :
    HasFDerivAt (gnomonicFlatGradient : E → E) (-ContinuousLinearMap.id ℝ E) 0 := by
  have hs := ((gnomonicFlatScalar_contDiff (E := E)).pow 3).neg.differentiable
    (by simp)
  have hd := (hs (0:E)).hasFDerivAt.smul (hasFDerivAt_id (𝕜 := ℝ) (0:E))
  convert hd using 1
  ext v
  simp [gnomonicFlatScalar]

theorem gnomonicFlatGradient_hessian_at_zero :
    fderiv ℝ (gnomonicFlatGradient : E → E) 0 = -ContinuousLinearMap.id ℝ E :=
  hasFDerivAt_gnomonicFlatGradient_zero.fderiv

theorem exists_gnomonicFlatGradient_hessian_cap {η : ℝ} (hη : 0 < η) :
    ∃ ρ > (0:ℝ), ∀ u ∈ closedBall (0:E) ρ,
      ‖fderiv ℝ gnomonicFlatGradient u + ContinuousLinearMap.id ℝ E‖ < η := by
  have h := (gnomonicFlatGradient_contDiff (E := E)).continuous_fderiv (by simp)
  obtain ⟨r,hr,H⟩ := Metric.continuousAt_iff.mp (h.continuousAt (x := (0:E))) η hη
  refine ⟨r/2,half_pos hr,fun u hu => ?_⟩
  have hdu : dist u (0:E) < r := (mem_closedBall.mp hu).trans_lt (half_lt_self hr)
  simpa only [dist_eq_norm, gnomonicFlatGradient_hessian_at_zero, sub_neg_eq_add] using H hdu

theorem hasFDerivAt_gnomonicPole_inner {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] (q : V) (T : E →ₗᵢ[ℝ] V)
    (hq : ‖q‖ = 1) (horth : ∀ u, ⟪q,T u⟫_ℝ = 0) (u : E) :
    HasFDerivAt (fun u => ⟪q,gnomonicChart q T u⟫_ℝ)
      (innerSL ℝ (gnomonicFlatGradient u)) u := by
  have H (x : E) : ⟪q,gnomonicChart q T x⟫_ℝ = gnomonicFlatScalar x := by
    rw [gnomonicChart, real_inner_smul_right, inner_add_right, real_inner_self_eq_norm_sq, hq, horth]
    simp [gnomonicFlatScalar]
  simp_rw [H]
  exact hasFDerivAt_gnomonicFlatScalar u

theorem gnomonicPole_inner_gradient [CompleteSpace E] {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] (q : V) (T : E →ₗᵢ[ℝ] V)
    (hq : ‖q‖ = 1) (horth : ∀ u, ⟪q,T u⟫_ℝ = 0) (u : E) :
    (InnerProductSpace.toDual ℝ E).symm
      (fderiv ℝ (fun u => ⟪q,gnomonicChart q T u⟫_ℝ) u) = gnomonicFlatGradient u := by
  rw [(hasFDerivAt_gnomonicPole_inner q T hq horth u).fderiv]
  exact (InnerProductSpace.toDual ℝ E).symm_apply_apply _

end Falconer
