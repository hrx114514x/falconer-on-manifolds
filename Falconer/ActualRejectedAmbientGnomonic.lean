import Falconer.ActualRetainedGeometry
import Falconer.ActualRejectedAngularDrift
import Falconer.AngularFootprintBounds

open scoped InnerProductSpace Topology
open Set Filter
namespace Falconer
variable {E A : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup A] [InnerProductSpace ℝ A]

theorem retainedAngular_tangent_of_actual_radial
    {ψ : ℝ × (E × E) → ℝ} {U : Set (ℝ × (E × E))}
    (hU : IsOpen U) (e : ℝ) (q x : E) (hq : ‖q‖ = 1)
    (hmem : (e,(q,x)) ∈ U)
    (hd : DifferentiableAt ℝ ψ (e,(q,x)))
    (hinv : ∀ p, (e,(p,x)) ∈ U → radialNormalize p = radialNormalize q →
      ψ (e,(p,x)) = ψ (e,(q,x))) :
    ⟪retainedAngular ψ (e,(q,x)),q⟫_ℝ = 0 := by
  rw [retainedAngular_eq_slice hd, InnerProductSpace.toDual_symm_apply]
  let f : E → ℝ := fun p => ψ (e,(p,x))
  have hf : DifferentiableAt ℝ f q :=
    hd.comp q ((differentiableAt_const e).prodMk (differentiableAt_id.prodMk (differentiableAt_const x)))
  have hline : HasDerivAt (fun t : ℝ => t • q) q 1 := by
    simpa using (hasDerivAt_id (1:ℝ)).smul_const q
  have hf' : HasFDerivAt f (fderiv ℝ f q) ((1:ℝ) • q) := by simpa using hf.hasFDerivAt
  have hcomp := hf'.comp_hasDerivAt 1 hline
  have hconst : (fun t : ℝ => f (t • q)) =ᶠ[𝓝 1] fun _ => f q := by
    have hc : Continuous (fun t : ℝ => (e,(t • q,x))) :=
      continuous_const.prodMk ((continuous_id.smul continuous_const).prodMk continuous_const)
    have hm : ∀ᶠ t : ℝ in 𝓝 1, (e,(t • q,x)) ∈ U :=
      (hc.continuousAt (x := (1:ℝ))).eventually (hU.mem_nhds (by simpa using hmem))
    have hp : ∀ᶠ t : ℝ in 𝓝 1, 0 < t := Ioi_mem_nhds (by norm_num : (0:ℝ) < 1)
    filter_upwards [hm,hp] with t ht htp
    exact hinv _ ht (radialNormalize_pos_smul_eq htp q)
  have hz := (hasDerivAt_const (1:ℝ) (f q)).congr_of_eventuallyEq hconst
  have hcomp' : HasDerivAt (fun t : ℝ => f (t • q)) (fderiv ℝ f q q) 1 := by
    simpa [Function.comp_def] using hcomp
  exact hcomp'.unique hz

theorem rejectedChartSlope_gnomonic_zero_apply
    {ψ : ℝ × (E × E) → ℝ} (e : ℝ) (q x : E) (T : A →ₗᵢ[ℝ] E)
    (hd : DifferentiableAt ℝ ψ (e,(q,x))) (v : A) :
    rejectedChartSlope ψ (gnomonicChart q T) e x 0 v =
      ⟪e • retainedAngular ψ (e,(q,x)),T v⟫_ℝ := by
  let f : E → ℝ := fun p => ψ (e,(p,x))
  have hf : DifferentiableAt ℝ f q :=
    hd.comp q ((differentiableAt_const e).prodMk (differentiableAt_id.prodMk (differentiableAt_const x)))
  have h := hasDerivAt_phase_gnomonic_axis_gradient q T v hf
  have hchart : DifferentiableAt ℝ (fun a => f (gnomonicChart q T a)) 0 := by
    have hh : DifferentiableAt ℝ f (gnomonicChart q T (0:A)) := by simpa [gnomonicChart] using hf
    exact hh.comp 0 ((gnomonicChart_contDiff q T).differentiable (by simp) _ )
  have hf' : HasFDerivAt (fun a => f (gnomonicChart q T a)) (fderiv ℝ (fun a => f (gnomonicChart q T a)) 0) ((0:ℝ) • v) := by simpa using hchart.hasFDerivAt
  have hc := hf'.comp_hasDerivAt 0 (by simpa using (hasDerivAt_id (0:ℝ)).smul_const v : HasDerivAt (fun t : ℝ => t • v) v 0)
  have hc' : HasDerivAt (fun t : ℝ => f (gnomonicChart q T (t • v)))
      (fderiv ℝ (fun a => f (gnomonicChart q T a)) 0 v) 0 := by
    simpa [Function.comp_def] using hc
  have heq := hc'.unique h
  rw [rejectedChartSlope, ContinuousLinearMap.smul_apply, retainedAngular_eq_slice hd,
    real_inner_smul_left]
  exact congrArg (e • ·) heq


/-- The ambient rejection covector cannot hide any normal component from
the complete gnomonic tangent chart. -/
theorem retainedAngular_pair_le_chartSlope
    {ψ : ℝ × (E × E) → ℝ} (e : ℝ) (q x y : E) (T : A →ₗᵢ[ℝ] E)
    (hx : DifferentiableAt ℝ ψ (e,(q,x)))
    (hy : DifferentiableAt ℝ ψ (e,(q,y)))
    (hxt : ⟪retainedAngular ψ (e,(q,x)),q⟫_ℝ = 0)
    (hyt : ⟪retainedAngular ψ (e,(q,y)),q⟫_ℝ = 0)
    (hT : ∀ z : E, ⟪z,q⟫_ℝ = 0 → ∃ v : A, T v = z) :
    ‖e • retainedAngular ψ (e,(q,x)) - e • retainedAngular ψ (e,(q,y))‖ ≤
      ‖rejectedChartSlope ψ (gnomonicChart q T) e x 0 -
        rejectedChartSlope ψ (gnomonicChart q T) e y 0‖ := by
  let z := e • retainedAngular ψ (e,(q,x)) - e • retainedAngular ψ (e,(q,y))
  let L := rejectedChartSlope ψ (gnomonicChart q T) e x 0 -
        rejectedChartSlope ψ (gnomonicChart q T) e y 0
  change ‖z‖ ≤ ‖L‖
  have hzt : ⟪z,q⟫_ℝ = 0 := by simp [z,inner_sub_left,real_inner_smul_left,hxt,hyt]
  obtain ⟨v,hv⟩ := hT z hzt
  have hL : L v = ‖z‖^2 := by
    simp only [L,ContinuousLinearMap.sub_apply,rejectedChartSlope_gnomonic_zero_apply e q x T hx,
      rejectedChartSlope_gnomonic_zero_apply e q y T hy,← inner_sub_left, hv]
    change ⟪z,z⟫_ℝ = ‖z‖^2
    exact real_inner_self_eq_norm_sq z
  have hn : ‖v‖ = ‖z‖ := by rw [← T.norm_map v,hv]
  have hb := L.le_opNorm v
  rw [hL,hn,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)] at hb
  by_cases hh : ‖z‖ ≤ ‖L‖
  · exact hh
  · have hh' : ‖L‖ < ‖z‖ := lt_of_not_ge hh
    have hp : 0 < ‖z‖ := (norm_nonneg L).trans_lt hh'
    exfalso
    exact (not_lt_of_ge hb) (by nlinarith [mul_pos (sub_pos.mpr hh') hp])



/-- A failed actual ambient angular threshold supplies the chart threshold
needed by the genuine signed-axis rejection. Radial invariance is used
only on the open actual phase domain. -/
theorem actualRejected_ambient_to_gnomonic_floor
    {ψ : ℝ × (E × E) → ℝ} {U : Set (ℝ × (E × E))}
    (hU : IsOpen U) (e : ℝ) (q x y : E) (hq : ‖q‖ = 1)
    (T : A →ₗᵢ[ℝ] E)
    (hxm : (e,(q,x)) ∈ U) (hym : (e,(q,y)) ∈ U)
    (hx : DifferentiableAt ℝ ψ (e,(q,x))) (hy : DifferentiableAt ℝ ψ (e,(q,y)))
    (hinv : ∀ p z, (e,(p,z)) ∈ U → (e,(q,z)) ∈ U →
      radialNormalize p = radialNormalize q → ψ (e,(p,z)) = ψ (e,(q,z)))
    (hT : ∀ z : E, ⟪z,q⟫_ℝ = 0 → ∃ v : A, T v = z)
    {τ : ℝ}
    (hfail : τ < ‖e • retainedAngular ψ (e,(q,x)) - e • retainedAngular ψ (e,(q,y))‖) :
    τ < ‖rejectedChartSlope ψ (gnomonicChart q T) e x 0 -
        rejectedChartSlope ψ (gnomonicChart q T) e y 0‖ := by
  apply hfail.trans_le
  exact retainedAngular_pair_le_chartSlope e q x y T hx hy
    (retainedAngular_tangent_of_actual_radial hU e q x hq hxm hx (fun p h hp => hinv p x h hxm hp))
    (retainedAngular_tangent_of_actual_radial hU e q y hq hym hy (fun p h hp => hinv p y h hym hp)) hT

end Falconer
