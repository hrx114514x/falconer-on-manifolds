import Falconer.GnomonicAperture
import Mathlib.Analysis.InnerProductSpace.Dual

/-! Coverage and derivative comparison needed to turn an ambient gradient
exclusion into localization in the two gnomonic caps. -/
open scoped InnerProductSpace
namespace Falconer

variable {E V : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]

theorem exists_gnomonicCoord_of_hemisphere (q : V) (T : E →ₗᵢ[ℝ] V)
    (hq : ‖q‖ = 1) (ho : ∀ z, ⟪q,T z⟫_ℝ = 0)
    (honto : ∀ v : V, ⟪q,v⟫_ℝ = 0 → ∃ u, T u = v)
    {w : V} (hw : ‖w‖ = 1) (hpos : 0 < ⟪q,w⟫_ℝ) :
    ∃ z : E, gnomonicChart q T z = w := by
  let c := ⟪q,w⟫_ℝ
  have hc : 0 < c := hpos
  have hp : ⟪q,c⁻¹ • w - q⟫_ℝ = 0 := by
    rw [inner_sub_right,real_inner_smul_right,real_inner_self_eq_norm_sq,hq]
    change c⁻¹ * c - 1^2 = 0
    rw [inv_mul_cancel₀ hc.ne']
    norm_num
  obtain ⟨z,hz⟩ := honto _ hp
  have he : q + T z = c⁻¹ • w := by rw [hz]; abel
  have hn : 1 + ‖z‖^2 = ‖q + T z‖^2 := by
    rw [norm_add_sq_real,hq,ho,T.norm_map]
    ring
  have hden : Real.sqrt (1 + ‖z‖^2) = c⁻¹ := by
    rw [hn,Real.sqrt_sq (norm_nonneg _),he,norm_smul,Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hc),hw,mul_one]
  refine ⟨z,?_⟩
  rw [gnomonicChart,hden,he,inv_inv,smul_smul,mul_inv_cancel₀ hc.ne',one_smul]

theorem exists_gnomonicCoord_of_chord (q : V) (T : E →ₗᵢ[ℝ] V)
    (hq : ‖q‖ = 1) (ho : ∀ z, ⟪q,T z⟫_ℝ = 0)
    (honto : ∀ v : V, ⟪q,v⟫_ℝ = 0 → ∃ u, T u = v)
    {w : V} (hw : ‖w‖ = 1) {η : ℝ} (hη : η ≤ 1/2) (hw' : ‖w-q‖ ≤ η) :
    ∃ z : E, gnomonicChart q T z = w ∧ ‖z‖ ≤ (8/7:ℝ)*η := by
  have hh : ‖w-q‖ ^ 2 = 2 - 2*⟪q,w⟫_ℝ := by
    rw [norm_sub_sq_real,hw,hq,real_inner_comm q w]
    ring
  have hb := pow_le_pow_left₀ (norm_nonneg _) (hw'.trans hη) 2
  have hc : 0 < ⟪q,w⟫_ℝ := by nlinarith
  obtain ⟨z,hz⟩ := exists_gnomonicCoord_of_hemisphere q T hq ho honto hw hc
  refine ⟨z,hz,norm_le_of_gnomonic_chord q T hq ho z hη ?_⟩
  rwa [hz]

theorem gnomonic_gradient_norm_le_ambient [CompleteSpace E] [CompleteSpace V]
    (q : V) (T : E →ₗᵢ[ℝ] V) (z : E) {f : V → ℝ}
    (hf : DifferentiableAt ℝ f (gnomonicChart q T z)) :
    ‖(InnerProductSpace.toDual ℝ E).symm (fderiv ℝ (f ∘ gnomonicChart q T) z)‖ ≤
      ‖fderiv ℝ (gnomonicChart q T) z‖ *
        ‖(InnerProductSpace.toDual ℝ V).symm (fderiv ℝ f (gnomonicChart q T z))‖ := by
  have hg := (gnomonicChart_contDiff q T).differentiable (by simp) z
  rw [(hf.hasFDerivAt.comp z hg.hasFDerivAt).fderiv]
  simpa only [LinearIsometryEquiv.norm_map,mul_comm] using
    (ContinuousLinearMap.opNorm_comp_le (fderiv ℝ f (gnomonicChart q T z)) (fderiv ℝ (gnomonicChart q T) z))

end Falconer
