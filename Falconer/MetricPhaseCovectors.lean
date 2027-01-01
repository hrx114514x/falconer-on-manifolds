import Falconer.MetricPhaseDifferential

/-! From the joint first-variation formula, read off the actual physical
spatial covector and the angular footprint at a unit direction. -/
open scoped InnerProductSpace
namespace Falconer

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem metricPhase_physical_spatial_covector
    {φ : MetricPhaseInput E → ℝ} {e : ℝ} (he : e ≠ 0) {q z W : E}
    (hφ : DifferentiableAt ℝ φ ((e,q),z))
    (hD : ∀ v, fderiv ℝ φ ((e,q),z) ((0,0),v) = ⟪W,e • v⟫_ℝ) :
    HasFDerivAt (fun x : E ↦ φ ((e,q),e⁻¹ • x)) (innerSL ℝ W) (e • z) := by
  have h₁ := (hasFDerivAt_id (𝕜 := ℝ) (e • z)).const_smul e⁻¹
  have harg := (hasFDerivAt_const (𝕜 := ℝ) (e,q) (e • z)).prodMk h₁
  have hs : e⁻¹ • (e • z) = z := by rw [smul_smul,inv_mul_cancel₀ he,one_smul]
  have hh : HasFDerivAt φ (fderiv ℝ φ ((e,q),z)) ((e,q),e⁻¹ • (e • z)) := by
    rw [hs]
    exact hφ.hasFDerivAt
  have hc := hh.comp (e • z) harg
  convert hc using 1
  ext v
  change ⟪W,v⟫_ℝ = fderiv ℝ φ ((e,q),z) ((0,0),e⁻¹ • v)
  rw [hD,smul_smul,mul_inv_cancel₀ he,one_smul]

theorem metricPhase_unit_angular_covector
    {φ : MetricPhaseInput E → ℝ} {e c : ℝ} {q z P : E} (hq : ‖q‖ = 1)
    (hφ : DifferentiableAt ℝ φ ((e,q),z)) (hperp : ⟪q,P⟫_ℝ = 0)
    (hD : ∀ v, fderiv ℝ φ ((e,q),z) ((0,v),0) =
      c * ⟪P,fderiv ℝ radialNormalize q v⟫_ℝ) :
    HasFDerivAt (fun u : E ↦ φ ((e,u),z)) (innerSL ℝ (c • P)) q := by
  have ha := ((hasFDerivAt_const (𝕜 := ℝ) e q).prodMk (hasFDerivAt_id (𝕜 := ℝ) q)).prodMk (hasFDerivAt_const (𝕜 := ℝ) z q)
  have hc := hφ.hasFDerivAt.comp q ha
  convert hc using 1
  ext v
  change ⟪c • P,v⟫_ℝ = fderiv ℝ φ ((e,q),z) ((0,v),0)
  rw [hD,(hasFDerivAt_radialNormalize_unit q hq).fderiv,real_inner_smul_left]
  have hperp' : ⟪P,q⟫_ℝ = 0 := by rwa [real_inner_comm]
  simp [angularProjection,inner_sub_right,real_inner_smul_right,hperp']

/-- Equality of the angular derivatives forces equality of the feet whenever
the footprint map is injective on the actual foot set. -/
theorem metricPhase_pair_critical_same_foot
    {φx φy : E → ℝ} {q Px Py : E} {c : E → ℝ} {K : Set E}
    (hx : HasFDerivAt φx (innerSL ℝ (c Px • Px)) q)
    (hy : HasFDerivAt φy (innerSL ℝ (c Py • Py)) q)
    (hcrit : fderiv ℝ (fun a ↦ φx a - φy a) q = 0)
    (hK : Set.InjOn (fun p ↦ c p • p) K) (hPx : Px ∈ K) (hPy : Py ∈ K) :
    Px = Py := by
  apply hK hPx hPy
  apply ext_inner_right ℝ
  intro v
  have h := congrArg (fun f : E →L[ℝ] ℝ ↦ f v) ((hx.sub hy).fderiv.symm.trans hcrit)
  change ⟪c Px • Px,v⟫_ℝ - ⟪c Py • Py,v⟫_ℝ = 0 at h
  exact sub_eq_zero.mp h

end Falconer
