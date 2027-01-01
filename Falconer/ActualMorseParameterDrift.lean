import Falconer.SmoothPatchPhysicalMorseParameter
import Falconer.ActualStationaryRootLipschitz
import Falconer.AngularFootprintBounds

open Set Metric Filter
open scoped ContDiff Topology
namespace Falconer
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Normalizing a nonzero genuine chord costs only inverse chord
length. The estimate is asymmetric, so the frozen witness's
separation suffices for the other actual pair. -/
theorem actual_radialNormalize_drift {u v : E} {ρ : ℝ}
    (hρ : 0<ρ) (hu : ρ≤‖u‖) (hv : v≠0) :
    dist (radialNormalize u) (radialNormalize v) ≤ (2/ρ)*dist u v := by
  have hu0 : 0<‖u‖ := hρ.trans_le hu
  have hv0 : 0<‖v‖ := norm_pos_iff.mpr hv
  have he : radialNormalize u-radialNormalize v =
      ‖u‖⁻¹ • (u-v)+(‖u‖⁻¹-‖v‖⁻¹) • v := by
    unfold radialNormalize
    rw [smul_sub,sub_smul]
    abel
  have hnorm := abs_norm_sub_norm_le u v
  have hnum : |‖u‖⁻¹-‖v‖⁻¹| *‖v‖ = |‖u‖-‖v‖|/‖u‖ := by
    rw [show ‖u‖⁻¹-‖v‖⁻¹ = (‖v‖-‖u‖)/(‖u‖*‖v‖) by field_simp [hu0.ne',hv0.ne'] <;> ring,
      abs_div,abs_mul,abs_of_pos hu0,abs_of_pos hv0,abs_sub_comm ‖v‖ ‖u‖]
    field_simp <;> ring
  rw [dist_eq_norm,he,dist_eq_norm]
  calc
    _ ≤ ‖‖u‖⁻¹ • (u-v)‖ + ‖(‖u‖⁻¹-‖v‖⁻¹) • v‖ := norm_add_le _ _
    _ = ‖u-v‖/‖u‖ + |‖u‖-‖v‖|/‖u‖ := by
      rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr hu0.le),hnum,
        div_eq_mul_inv]
      ring
    _ ≤ ‖u-v‖/‖u‖+‖u-v‖/‖u‖ := add_le_add_left (div_le_div_of_nonneg_right hnorm hu0.le) _
    _ = (2/‖u‖)*‖u-v‖ := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left (by norm_num) hρ hu) (norm_nonneg _)

/-- Real normalized parameters of two actual ordered physical pairs
with the same positive zoom scale. The only inverse spatial loss
is the separation scale ρ, not an arbitrary derivative bound. -/
theorem actualPhysicalMorseParameter_drift
    {a ρ : ℝ} (ha : 0<a) (hρ : 0<ρ) (x y x' y' : E)
    (hsep : ρ≤dist y x) (hne : x'≠y') :
    dist (smoothPatchPhysicalMorseParameter a (x,y))
      (smoothPatchPhysicalMorseParameter a (x',y')) ≤
      max a⁻¹ (2/ρ)*(dist x x'+dist y y') := by
  have hsum : 0 ≤ dist x x'+dist y y' := by positivity
  have hC₁ : a⁻¹ ≤ max a⁻¹ (2/ρ) := le_max_left _ _
  have hC₂ : 2/ρ ≤ max a⁻¹ (2/ρ) := le_max_right _ _
  have hdiff : ‖(y-x)-(y'-x')‖ ≤ dist x x'+dist y y' := by
    rw [show (y-x)-(y'-x') = (y-y')-(x-x') by abel,dist_eq_norm,dist_eq_norm]
    rw [add_comm]
    exact norm_sub_le _ _
  unfold smoothPatchPhysicalMorseParameter
  rw [Prod.dist_eq,dist_self,max_le_iff]
  refine ⟨by positivity,?_⟩
  rw [Prod.dist_eq,max_le_iff]
  refine ⟨?_,?_⟩
  · rw [dist_eq_norm,← smul_sub,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr ha),← dist_eq_norm]
    calc
      _ ≤ a⁻¹*(dist x x'+dist y y') := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right dist_nonneg) (inv_nonneg.mpr ha.le)
      _ ≤ _ := mul_le_mul_of_nonneg_right hC₁ hsum
  · rw [Prod.dist_eq,max_le_iff]
    refine ⟨?_,?_⟩
    · rw [Real.dist_eq]
      calc
        _ ≤ ‖a⁻¹ • (y-x)-a⁻¹ • (y'-x')‖ := abs_norm_sub_norm_le _ _
        _ = a⁻¹*‖(y-x)-(y'-x')‖ := by rw [← smul_sub,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr ha)]
        _ ≤ a⁻¹*(dist x x'+dist y y') := mul_le_mul_of_nonneg_left hdiff (inv_nonneg.mpr ha.le)
        _ ≤ _ := mul_le_mul_of_nonneg_right hC₁ hsum
    · rw [radialNormalize_pos_smul_eq (inv_pos.mpr ha),radialNormalize_pos_smul_eq (inv_pos.mpr ha)]
      calc
        _ ≤ (2/ρ)*dist (y-x) (y'-x') :=
          actual_radialNormalize_drift hρ (by rwa [dist_eq_norm] at hsep) (sub_ne_zero.mpr hne.symm)
        _ ≤ (2/ρ)*(dist x x'+dist y y') := mul_le_mul_of_nonneg_left (by simpa [dist_eq_norm] using hdiff) (by positivity)
        _ ≤ _ := mul_le_mul_of_nonneg_right hC₂ hsum
end
end Falconer
