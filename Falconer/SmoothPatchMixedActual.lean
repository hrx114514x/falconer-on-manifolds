import Falconer.SmoothPatchDirectionKernel
import Falconer.CoordinateMetricCalibration
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic

/-! The charged patch mixed-rank argument in the Riemannian case uses
the fixed metric at the second pin and the actual inverse logarithm.
No sphere chart is needed: the frequency row kills the radial component
and the remaining rows test the angular component against its own tangent
plane. The tangent equality and local reverse-Gauss inputs are explicit. -/
open Set Filter
open scoped InnerProductSpace Topology
namespace Falconer
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem smoothPatch_fixed_radius_derivative (G : E → E →L[ℝ] E) (y x : E)
    (Log : E → E) (B : E →L[ℝ] E)
    (hLog : HasFDerivAt Log B x)
    (hp : 0 < ⟪G y (Log x),Log x⟫_ℝ)
    (hsym : ∀ v w, ⟪G y v,w⟫_ℝ = ⟪G y w,v⟫_ℝ) :
    HasFDerivAt (fun z => coordinateMetricSpeed G y (Log z))
      ((innerSL ℝ (G y ((coordinateMetricSpeed G y (Log x))⁻¹ • Log x))).comp B) x := by
  have hd : HasFDerivAt (fun z => ⟪G y (Log z), Log z⟫_ℝ)
      (2 • (innerSL ℝ (G y (Log x))).comp B) x := by
    have h := ((G y).hasFDerivAt.comp x hLog).inner ℝ hLog
    convert h using 1
    ext w
    simp [hsym (B w) (Log x),two_mul,ContinuousLinearMap.comp_apply]
  have hs := hd.sqrt hp.ne'
  unfold coordinateMetricSpeed
  convert hs using 1
  ext w
  simp only [ContinuousLinearMap.smul_apply,ContinuousLinearMap.comp_apply,
    innerSL_apply,smul_eq_mul,map_smul,real_inner_smul_left]
  field_simp [(Real.sqrt_pos.2 hp).ne']
  ring

/-- The reverse logarithm and terminal unit law give positive radius
symmetry directly; no metric distance symmetry is assumed here. -/
theorem smoothPatch_reverse_radius_eq (G : E → E →L[ℝ] E)
    (Log : E × E → E) (x y w : E)
    (hr : 0 < coordinateMetricSpeed G x (Log (x,y)))
    (hrev : Log (y,x) = -w)
    (hunit : ⟪G y ((coordinateMetricSpeed G x (Log (x,y)))⁻¹ • w),
      (coordinateMetricSpeed G x (Log (x,y)))⁻¹ • w⟫_ℝ = 1) :
    coordinateMetricSpeed G x (Log (x,y)) =
      coordinateMetricSpeed G y (Log (y,x)) := by
  let r := coordinateMetricSpeed G x (Log (x,y))
  have he : coordinateMetricSpeed G y (r⁻¹ • w) = 1 := by
    unfold coordinateMetricSpeed
    rw [hunit,Real.sqrt_one]
  have hr' : r ≠ 0 := hr.ne'
  have hh : w = r • (r⁻¹ • w) := by rw [smul_smul,mul_inv_cancel₀ hr',one_smul]
  have hs : coordinateMetricSpeed G y w = r := by
    calc
      _ = coordinateMetricSpeed G y (r • (r⁻¹ • w)) := congrArg (coordinateMetricSpeed G y) hh
      _ = r := by
        rw [coordinateMetricSpeed_smul,abs_of_pos hr]
        rw [he,mul_one]
  rw [hrev,←neg_one_smul ℝ w,coordinateMetricSpeed_smul,hs]
  norm_num [r]

/-- The reversed terminal Gauss law is the initial law for the same
distance provided local radius symmetry and the exact reverse log. -/
theorem smoothPatch_initial_covector (G : E → E →L[ℝ] E)
    (Log : E × E → E) (x y w : E)
    (hrev : Log (y,x) = -w)
    (hsym : ∀ᶠ z in 𝓝 y, coordinateMetricSpeed G z (Log (z,x)) =
      coordinateMetricSpeed G x (Log (x,z)))
    (hrad : coordinateMetricSpeed G x (Log (x,y)) =
      coordinateMetricSpeed G y (Log (y,x)))
    (hGauss : HasFDerivAt (fun z => coordinateMetricSpeed G x (Log (x,z)))
      (innerSL ℝ (G y ((coordinateMetricSpeed G x (Log (x,y)))⁻¹ • w))) y) :
    HasFDerivAt (fun z => coordinateMetricSpeed G z (Log (z,x)))
      (-(innerSL ℝ (G y ((coordinateMetricSpeed G y (Log (y,x)))⁻¹ • Log (y,x))))) y := by
  have h := hGauss.congr_of_eventuallyEq hsym
  rw [hrad] at h
  rw [hrev] at h ⊢
  simpa [smul_neg] using h

set_option maxHeartbeats 1000000 in
/-- On an open off-diagonal product neighborhood, the reversed unit
Gauss law supplies the local initial endpoint differential for every
nearby first-endpoint variable. -/
theorem smoothPatch_initial_covector_eventually (G : E → E →L[ℝ] E)
    (Log : E × E → E) (W : E × E → E) (T : Set (E × E))
    (hT : IsOpen T) (x y : E) (hxy : (x,y) ∈ T)
    (hpos : ∀ p ∈ T, 0 < coordinateMetricSpeed G p.1 (Log p))
    (hrev : ∀ p ∈ T, Log (p.2,p.1) = -W p)
    (hGauss : ∀ p ∈ T, HasFDerivAt
      (fun z => coordinateMetricSpeed G p.1 (Log (p.1,z)))
      (innerSL ℝ (G p.2 ((coordinateMetricSpeed G p.1 (Log p))⁻¹ • W p))) p.2)
    (hunit : ∀ p ∈ T, ⟪G p.2 ((coordinateMetricSpeed G p.1 (Log p))⁻¹ • W p),
      (coordinateMetricSpeed G p.1 (Log p))⁻¹ • W p⟫_ℝ = 1) :
    ∀ᶠ z in 𝓝 x, HasFDerivAt
      (fun q => coordinateMetricSpeed G q (Log (q,z)))
      (-(innerSL ℝ (G y ((coordinateMetricSpeed G y (Log (y,z)))⁻¹ • Log (y,z))))) y := by
  have hsym (a b : E) (hp : (a,b) ∈ T) :
      coordinateMetricSpeed G a (Log (a,b)) =
      coordinateMetricSpeed G b (Log (b,a)) :=
    smoothPatch_reverse_radius_eq G Log a b (W (a,b)) (hpos (a,b) hp) (hrev (a,b) hp) (hunit (a,b) hp)
  have he : ∀ᶠ z in 𝓝 x, (z,y) ∈ T :=
    ((continuous_id.prodMk continuous_const).continuousAt : ContinuousAt (fun z : E => (z,y)) x).eventually_mem (hT.mem_nhds hxy)
  filter_upwards [he] with z hz
  have he' : ∀ᶠ q in 𝓝 y, (z,q) ∈ T :=
    ((continuous_const.prodMk continuous_id).continuousAt : ContinuousAt (fun q : E => (z,q)) y).eventually_mem (hT.mem_nhds hz)
  have hs : ∀ᶠ q in 𝓝 y, coordinateMetricSpeed G q (Log (q,z)) =
      coordinateMetricSpeed G z (Log (z,q)) :=
    he'.mono fun q hq => (hsym z q hq).symm
  exact smoothPatch_initial_covector G Log z y (W (z,y)) (hrev (z,y) hz) hs (hsym z y hz) (hGauss (z,y) hz)

/-- The derivative of the restricted initial covector in the first
endpoint direction; the metric at the pin is held fixed. -/
theorem smoothPatch_initial_covector_row (G : E → E →L[ℝ] E)
    (y x η : E) (π : E → E) (P : E →L[ℝ] E) (τ : ℝ)
    (hπ : HasFDerivAt π P x)
    (hsym : ∀ v w, ⟪G y v,w⟫_ℝ = ⟪G y w,v⟫_ℝ) :
    HasFDerivAt (fun z => -τ * ⟪G y (π z),η⟫_ℝ)
      ((-τ) • (innerSL ℝ (G y η)).comp P) x := by
  have h : HasFDerivAt (fun z => -τ * ⟪G y η,π z⟫_ℝ)
      ((-τ) • (innerSL ℝ (G y η)).comp P) x := by
    simpa using (((innerSL ℝ (G y η)).hasFDerivAt.comp x hπ).const_mul (-τ))
  apply h.congr_of_eventuallyEq
  filter_upwards [] with z
  rw [hsym (π z) η]

/-- Upgrade the initial covector identity to the actual mixed derivative
of the radial distance phase. The initial covector must hold locally in
the first endpoint, not only at the anchor. -/
theorem smoothPatch_actual_distance_mixed_row (G : E → E →L[ℝ] E)
    (Log : E × E → E) (x y η : E) (τ : ℝ)
    (π : E → E) (P : E →L[ℝ] E)
    (hπ : HasFDerivAt π P x)
    (hinit : ∀ᶠ z in 𝓝 x, HasFDerivAt
      (fun q => coordinateMetricSpeed G q (Log (q,z)))
      (-(innerSL ℝ (G y (π z)))) y)
    (hsym : ∀ v w, ⟪G y v,w⟫_ℝ = ⟪G y w,v⟫_ℝ) :
    HasFDerivAt
      (fun z => τ * fderiv ℝ (fun q => coordinateMetricSpeed G q (Log (q,z))) y η)
      ((-τ) • (innerSL ℝ (G y η)).comp P) x := by
  apply (smoothPatch_initial_covector_row G y x η π P τ hπ hsym).congr_of_eventuallyEq
  filter_upwards [hinit] with z hz
  rw [hz.fderiv]
  simp [mul_neg,neg_mul]

/-- Local left and right inverse equations suffice to derive tangent
pullback membership and injectivity, without assuming an inverse
differential as a separate premise. -/
theorem smoothPatch_tangent_pullback
    (Exp Log : E → E) (x : E) (D B : E →L[ℝ] E)
    (hExp : HasFDerivAt Exp D (Log x)) (hLog : HasFDerivAt Log B x)
    (hE : Exp (Log x) = x)
    (hright : ∀ᶠ z in 𝓝 x, Exp (Log z) = z)
    (hleft : ∀ᶠ w in 𝓝 (Log x), Log (Exp w) = w)
    (H : Submodule ℝ E) :
    Function.Injective B ∧
    ∀ h ∈ H.map D.toLinearMap, B h ∈ H := by
  have h₁ := (hExp.comp x hLog).congr_of_eventuallyEq
    (hright.mono fun z hz => hz.symm)
  have h₁' := h₁.unique (hasFDerivAt_id x)
  have hLog' : HasFDerivAt Log B (Exp (Log x)) := hE.symm ▸ hLog
  have h₂ := (hLog'.comp (Log x) hExp).congr_of_eventuallyEq
    (hleft.mono fun z hz => hz.symm)
  have h₂' := h₂.unique (hasFDerivAt_id (Log x))
  constructor
  · intro u v he
    have hu : D (B u) = u := congrArg (fun L : E →L[ℝ] E => L u) h₁'
    have hv : D (B v) = v := congrArg (fun L : E →L[ℝ] E => L v) h₁'
    rw [he] at hu
    exact hu.symm.trans hv
  · intro h hh
    obtain ⟨w,hw,hw'⟩ := Submodule.mem_map.mp hh
    have hBw : B (D w) = w := congrArg (fun L : E →L[ℝ] E => L w) h₂'
    rw [← hw',show D.toLinearMap w = D w from rfl,hBw]
    exact hw

/-- Mixed frequency and tangent covector rows have zero common kernel
on the true tangent of the exponential image, provided the initial
logarithm belongs to the pin tangent plane. -/
theorem smoothPatch_actual_mixed_zero_kernel
    (G : E → E →L[ℝ] E) (y x : E) (Log : E → E)
    (B : E →L[ℝ] E) (hLog : HasFDerivAt Log B x)
    (hp : 0 < ⟪G y (Log x),Log x⟫_ℝ)
    (hsym : ∀ v w, ⟪G y v,w⟫_ℝ = ⟪G y w,v⟫_ℝ)
    (hmetric : ∀ v ≠ 0, 0 < ⟪G y v,v⟫_ℝ)
    (H : Submodule ℝ E) (τ : ℝ) (hτ : τ ≠ 0)
    (hB : Function.Injective B)
    (h : E) (hh : B h ∈ H)
    (hrad : fderiv ℝ (fun z => coordinateMetricSpeed G y (Log z)) x h = 0)
    (hmixed : ∀ η ∈ H,
      fderiv ℝ (fun z => -τ * ⟪G y ((coordinateMetricSpeed G y (Log z))⁻¹ • Log z),η⟫_ℝ) x h = 0) :
    h = 0 := by
  let ρ := fun z => coordinateMetricSpeed G y (Log z)
  let π := fun z => (ρ z)⁻¹ • Log z
  let R := (innerSL ℝ (G y ((ρ x)⁻¹ • Log x))).comp B
  have hr : 0 < ρ x := Real.sqrt_pos.2 hp
  have hR : HasFDerivAt ρ R x := smoothPatch_fixed_radius_derivative G y x Log B hLog hp hsym
  obtain ⟨hd,hid⟩ := smoothPatch_direction_differential hLog hR hr.ne'
  have hz : R h = 0 := by rwa [←hR.fderiv]
  have hrow := smoothPatch_initial_covector_row G y x (B h) π _ τ hd.hasFDerivAt hsym
  have htest := hmixed (B h) hh
  change fderiv ℝ (fun z => -τ * ⟪G y (π z),B h⟫_ℝ) x h = 0 at htest
  rw [hrow.fderiv] at htest
  simp only [ContinuousLinearMap.smul_apply,ContinuousLinearMap.comp_apply,
    innerSL_apply,smul_eq_mul] at htest
  have hw : ⟪G y (B h), fderiv ℝ π x h⟫_ℝ = 0 :=
    (mul_eq_zero.mp htest).resolve_left (neg_ne_zero.mpr hτ)
  have he : B h = ρ x • fderiv ℝ π x h := by
    simpa [hz] using hid h
  have hzero : ⟪G y (B h),B h⟫_ℝ = 0 := by
    calc
      _ = ⟪G y (B h),ρ x • fderiv ℝ π x h⟫_ℝ := congrArg (fun w => ⟪G y (B h),w⟫_ℝ) he
      _ = 0 := by rw [real_inner_smul_right,hw,mul_zero]
  apply hB
  rw [map_zero]
  by_contra hn
  exact (ne_of_gt (hmetric _ hn)) hzero

/-- Apply the zero-kernel result without imposing an independent inverse
derivative hypothesis: the local Exp/Log equations provide it. Equality
of input tangent space with the Exp image means exactly membership in
the image of the fixed pin tangent H under D. -/
theorem smoothPatch_actual_mixed_injective_on_tangent
    (G : E → E →L[ℝ] E) (y x : E) (Exp Log : E → E)
    (D B : E →L[ℝ] E) (hExp : HasFDerivAt Exp D (Log x))
    (hLog : HasFDerivAt Log B x)
    (hE : Exp (Log x) = x)
    (hright : ∀ᶠ z in 𝓝 x, Exp (Log z) = z)
    (hleft : ∀ᶠ w in 𝓝 (Log x), Log (Exp w) = w)
    (hp : 0 < ⟪G y (Log x),Log x⟫_ℝ)
    (hsym : ∀ v w, ⟪G y v,w⟫_ℝ = ⟪G y w,v⟫_ℝ)
    (hmetric : ∀ v ≠ 0, 0 < ⟪G y v,v⟫_ℝ)
    (H : Submodule ℝ E) (τ : ℝ) (hτ : τ ≠ 0) :
    ∀ h₁ ∈ H.map D.toLinearMap, ∀ h₂ ∈ H.map D.toLinearMap,
      fderiv ℝ (fun z => coordinateMetricSpeed G y (Log z)) x h₁ =
        fderiv ℝ (fun z => coordinateMetricSpeed G y (Log z)) x h₂ →
      (∀ η ∈ H,
        fderiv ℝ (fun z => -τ * ⟪G y ((coordinateMetricSpeed G y (Log z))⁻¹ • Log z),η⟫_ℝ) x h₁ =
          fderiv ℝ (fun z => -τ * ⟪G y ((coordinateMetricSpeed G y (Log z))⁻¹ • Log z),η⟫_ℝ) x h₂) →
        h₁ = h₂ := by
  obtain ⟨hinj,hmem⟩ := smoothPatch_tangent_pullback Exp Log x D B hExp hLog hE hright hleft H
  intro h₁ hh₁ h₂ hh₂ heq hrows
  apply sub_eq_zero.mp
  apply smoothPatch_actual_mixed_zero_kernel G y x Log B hLog hp hsym hmetric H τ hτ hinj
    (h₁-h₂) (hmem _ ((H.map D.toLinearMap).sub_mem hh₁ hh₂))
  · rw [map_sub,heq,sub_self]
  · intro η hη
    rw [map_sub,hrows η hη,sub_self]

/-- Actual mixed derivative rows of the distance, evaluated on the pin
tangent, determine the input tangent vector. The local initial covector
law is provided by smoothPatch_initial_covector on the shared collar.
Both local inverse equations provide the exact derivative pullback. -/
theorem smoothPatch_actual_phase_mixed_rank
    (G : E → E →L[ℝ] E) (y x : E)
    (Exp : E → E) (Log : E × E → E)
    (D B : E →L[ℝ] E) (hExp : HasFDerivAt Exp D (Log (y,x)))
    (hLog : HasFDerivAt (fun z => Log (y,z)) B x)
    (hE : Exp (Log (y,x)) = x)
    (hright : ∀ᶠ z in 𝓝 x, Exp (Log (y,z)) = z)
    (hleft : ∀ᶠ w in 𝓝 (Log (y,x)), Log (y,Exp w) = w)
    (hp : 0 < ⟪G y (Log (y,x)),Log (y,x)⟫_ℝ)
    (hsym : ∀ v w, ⟪G y v,w⟫_ℝ = ⟪G y w,v⟫_ℝ)
    (hmetric : ∀ v ≠ 0, 0 < ⟪G y v,v⟫_ℝ)
    (hinit : ∀ᶠ z in 𝓝 x, HasFDerivAt
      (fun q => coordinateMetricSpeed G q (Log (q,z)))
      (-(innerSL ℝ (G y ((coordinateMetricSpeed G y (Log (y,z)))⁻¹ • Log (y,z))))) y)
    (H : Submodule ℝ E) (τ : ℝ) (hτ : τ ≠ 0) :
    ∀ h₁ ∈ H.map D.toLinearMap, ∀ h₂ ∈ H.map D.toLinearMap,
      fderiv ℝ (fun z => coordinateMetricSpeed G y (Log (y,z))) x h₁ =
        fderiv ℝ (fun z => coordinateMetricSpeed G y (Log (y,z))) x h₂ →
      (∀ η ∈ H,
        fderiv ℝ (fun z => τ * fderiv ℝ
          (fun q => coordinateMetricSpeed G q (Log (q,z))) y η) x h₁ =
        fderiv ℝ (fun z => τ * fderiv ℝ
          (fun q => coordinateMetricSpeed G q (Log (q,z))) y η) x h₂) →
        h₁ = h₂ := by
  let ρ := fun z => coordinateMetricSpeed G y (Log (y,z))
  let π := fun z => (ρ z)⁻¹ • Log (y,z)
  have hr : 0 < ρ x := Real.sqrt_pos.2 hp
  have hrad := smoothPatch_fixed_radius_derivative G y x (fun z => Log (y,z)) B hLog hp hsym
  have hd : DifferentiableAt ℝ π x :=
    (hrad.differentiableAt.inv hr.ne').smul hLog.differentiableAt
  intro h₁ hh₁ h₂ hh₂ heq hrows
  apply smoothPatch_actual_mixed_injective_on_tangent G y x Exp (fun z => Log (y,z)) D B
    hExp hLog hE hright hleft hp hsym hmetric H τ hτ h₁ hh₁ h₂ hh₂ heq
  intro η hη
  have he := hrows η hη
  have hrow := smoothPatch_initial_covector_row G y x η π _ τ hd.hasFDerivAt hsym
  have hrow' := smoothPatch_actual_distance_mixed_row G Log x y η τ π _ hd.hasFDerivAt hinit hsym
  rw [hrow'.fderiv] at he
  change fderiv ℝ (fun z => -τ * ⟪G y (π z),η⟫_ℝ) x h₁ =
      fderiv ℝ (fun z => -τ * ⟪G y (π z),η⟫_ℝ) x h₂
  rwa [hrow.fderiv]

end Falconer
