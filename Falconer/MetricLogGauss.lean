import Falconer.KoszulGauss
import Falconer.MetricLocalExp
import Falconer.CoordinateMetricCalibration
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.Deriv.Inv

/-! Gauss pairing and distance differential for a fixed-base smooth
exponential ray. Actual metric spray variation supplies the Gauss law;
the inverse chart supplies the terminal derivative inverse. Intrinsic
minimality is not asserted here. -/
open Set Filter
open scoped InnerProductSpace ContDiff Topology
namespace Falconer

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E]

/-- On the true smooth family of ray variations, integrate the Gauss law
from the common initial basepoint. -/
theorem metricLogGauss_pair_family
    {G : E → E →L[ℝ] E} {q : ℝ × ℝ → E} {U : Set E}
    (hU : IsOpen U) (hG : ContDiffOn ℝ ∞ G U)
    (hp : ∀ x ∈ U, ∀ v ≠ 0, 0 < ⟪G x v,v⟫_ℝ)
    (hsym : ∀ x ∈ U, ∀ v w, ⟪G x v,w⟫_ℝ = ⟪G x w,v⟫_ℝ)
    {I O : Set ℝ} (hI : IsOpen I) (hIc : Convex ℝ I) (hO : IsOpen O)
    (h0 : (0:ℝ) ∈ I) (hO0 : (0:ℝ) ∈ O)
    (hq : ∀ r ∈ O, ∀ t ∈ I, ContDiffAt ℝ 2 q (r,t) ∧ q (r,t) ∈ U)
    (hode : ∀ r ∈ O, ∀ t ∈ I,
      HasDerivAt (rayVelocity q r)
        (-metricSprayCoefficient G (q (r,t))
          (rayVelocity q r t) (rayVelocity q r t)) t)
    (x v w : E) (hx : x ∈ U)
    (hbase : ∀ r ∈ O, q (r,0) = x)
    (hinit : ∀ r ∈ O, rayVelocity q r 0 = v + r • w) :
    EqOn (rayGaussPair G q 0) (fun t => t * ⟪G x v,w⟫_ℝ) I := by
  have hb : ∀ᶠ r in 𝓝 (0:ℝ), q (r,0) = x :=
    by filter_upwards [hO.mem_nhds hO0] with r hr using hbase r hr
  have hv : ∀ᶠ r in 𝓝 (0:ℝ), rayVelocity q r 0 = v + r • w :=
    by filter_upwards [hO.mem_nhds hO0] with r hr using hinit r hr
  have hi := hasDerivAt_raySpeedSq_radial_init hb hv (hsym x hx)
  have hh := metric_gauss_family_from_initial_speed hU hG hp hsym hI hIc hO
    hO0 h0 hq (by exact hode) hi
  have hz := (hasDerivAt_const (0:ℝ) x).congr_of_eventuallyEq hb
  have hvar : rayVariation q 0 0 = 0 :=
    (hasDerivAt_ray_variation ((hq 0 hO0 0 h0).1.differentiableAt (by norm_num))).deriv.symm.trans hz.deriv
  have hpair : rayGaussPair G q 0 0 = 0 := by simp [rayGaussPair,hvar]
  simpa [hpair] using hh

/-- The variation family is constructed from the one smooth signed ray
map. Neither a prior Gauss pairing nor independently chosen paths enter. -/
theorem metricLogGauss_exp_pair
    {G : E → E →L[ℝ] E} {U : Set E}
    (hU : IsOpen U) (hG : ContDiffOn ℝ ∞ G U)
    (hp : ∀ x ∈ U, ∀ v ≠ 0, 0 < ⟪G x v,v⟫_ℝ)
    (hsym : ∀ x ∈ U, ∀ v w, ⟪G x v,w⟫_ℝ = ⟪G x w,v⟫_ℝ)
    (W : Set (E × E)) (hW : IsOpen W)
    (Exp : E × E → E) (Ray : ℝ × (E × E) → E × E)
    (hRay : ContDiffOn ℝ ∞ Ray (Ioo (-2:ℝ) 2 ×ˢ W))
    (hFlow : ∀ z ∈ W, Ray (0,z) = z ∧
      (∀ t : ℝ, |t| ≤ 1 → scaleSprayVelocity t z ∈ W ∧
        (Ray (t,z)).1 = Exp (scaleSprayVelocity t z)) ∧
      ∀ t ∈ Ioo (-2:ℝ) 2, (Ray (t,z)).1 ∈ U ∧
        HasDerivAt (fun s : ℝ ↦ (Ray (s,z)).1) (Ray (t,z)).2 t ∧
        HasDerivAt (fun s : ℝ ↦ (Ray (s,z)).2)
          (-metricSprayCoefficient G (Ray (t,z)).1 (Ray (t,z)).2 (Ray (t,z)).2) t)
    (x v : E) (hxv : (x,v) ∈ W) (hx : x ∈ U)
    (D : E →L[ℝ] E) (hExp : HasFDerivAt (fun z => Exp (x,z)) D v) :
    ∀ w : E, ⟪G (Exp (x,v)) (Ray (1,(x,v))).2,D w⟫_ℝ =
      ⟪G x v,w⟫_ℝ := by
  intro w
  let I := Ioo (-2:ℝ) 2
  let O := (fun r : ℝ => (x,v+r • w)) ⁻¹' W
  let q : ℝ × ℝ → E := fun p => (Ray (p.2,(x,v+p.1 • w))).1
  have hO : IsOpen O := hW.preimage (by fun_prop)
  have hO0 : (0:ℝ) ∈ O := by simpa [O] using hxv
  have h0 : (0:ℝ) ∈ I := by norm_num [I]
  have h1 : (1:ℝ) ∈ I := by norm_num [I]
  have hq : ∀ r ∈ O, ∀ t ∈ I, ContDiffAt ℝ 2 q (r,t) ∧ q (r,t) ∈ U := by
    intro r hr t ht
    let f : ℝ × ℝ → ℝ × (E × E) := fun p => (p.2,(x,v+p.1 • w))
    have hf : ContDiff ℝ ∞ f := by dsimp [f]; fun_prop
    have hcomp := (hRay.comp hf.contDiffOn
      (s := O ×ˢ I) (fun p hp => ⟨hp.2,hp.1⟩)).fst
    refine ⟨(hcomp.contDiffAt ((hO.prod isOpen_Ioo).mem_nhds ⟨hr,ht⟩)).of_le (by exact WithTop.coe_le_coe.mpr (show (2 : ℕ∞) ≤ ⊤ from le_top)),?_⟩
    exact ((hFlow (x,v+r • w) hr).2.2 t ht).1
  have hvel : ∀ r ∈ O, ∀ t ∈ I, rayVelocity q r t = (Ray (t,(x,v+r • w))).2 := by
    intro r hr t ht
    exact (hasDerivAt_ray_time ((hq r hr t ht).1.differentiableAt (by norm_num))).unique
      ((hFlow (x,v+r • w) hr).2.2 t ht).2.1
  have hode : ∀ r ∈ O, ∀ t ∈ I, HasDerivAt (rayVelocity q r)
        (-metricSprayCoefficient G (q (r,t)) (rayVelocity q r t) (rayVelocity q r t)) t := by
    intro r hr t ht
    rw [hvel r hr t ht]
    apply (((hFlow (x,v+r • w) hr).2.2 t ht).2.2).congr_of_eventuallyEq
    filter_upwards [(show IsOpen I from isOpen_Ioo).mem_nhds ht] with t' ht'
    exact hvel r hr t' ht'
  have hb : ∀ r ∈ O, q (r,0) = x := by
    intro r hr
    exact congrArg Prod.fst (hFlow (x,v+r • w) hr).1
  have hi : ∀ r ∈ O, rayVelocity q r 0 = v+r • w := by
    intro r hr
    rw [hvel r hr 0 h0, (hFlow (x,v+r • w) hr).1]
  have hpair := metricLogGauss_pair_family hU hG hp hsym isOpen_Ioo
    (convex_Ioo _ _) hO h0 hO0 hq hode x v w hx hb hi h1
  have he : ∀ r ∈ O, q (r,1) = Exp (x,v+r • w) := by
    intro r hr
    simpa [q,scaleSprayVelocity] using ((hFlow (x,v+r • w) hr).2.1 1 (by norm_num)).2
  have hd : HasDerivAt (fun r : ℝ => Exp (x,v+r • w)) (D w) 0 := by
    have hv : HasDerivAt (fun r : ℝ => v+r • w) w 0 := by
      simpa using ((hasDerivAt_id (0:ℝ)).smul_const w).const_add v
    have hExp' : HasFDerivAt (fun z => Exp (x,z)) D (v+(0:ℝ) • w) := by simpa using hExp
    exact hExp'.comp_hasDerivAt 0 hv
  have hd' : HasDerivAt (fun r => q (r,1)) (D w) 0 := by
    apply hd.congr_of_eventuallyEq
    filter_upwards [hO.mem_nhds hO0] with r hr using he r hr
  have hvar : rayVariation q 0 1 = D w :=
    (hasDerivAt_ray_variation ((hq 0 hO0 1 h1).1.differentiableAt (by norm_num))).unique hd'
  simpa [rayGaussPair, hvar, hvel 0 hO0 1 h1, he 0 hO0] using hpair

/-- The derivative of the positive logarithmic radius is the Gauss terminal
unit covector, when Dexp times Dlog is the identity. -/
theorem metricLogGauss_radius_differential
    (G : E → E →L[ℝ] E) (Log : E → E) (x y v T : E)
    (D B : E →L[ℝ] E) (hLog : HasFDerivAt Log B y) (hv : Log y = v)
    (hp : 0 < ⟪G x v,v⟫_ℝ)
    (hsym : ∀ z w, ⟪G x z,w⟫_ℝ = ⟪G x w,z⟫_ℝ)
    (hpair : ∀ w, ⟪G y T,D w⟫_ℝ = ⟪G x v,w⟫_ℝ)
    (hinv : ∀ w, D (B w) = w) :
    HasFDerivAt (fun z => coordinateMetricSpeed G x (Log z))
      (innerSL ℝ (G y ((coordinateMetricSpeed G x v)⁻¹ • T))) y := by
  have hd : HasFDerivAt (fun z => ⟪G x (Log z), Log z⟫_ℝ)
      (2 • (innerSL ℝ (G x v)).comp B) y := by
    have h := ((G x).hasFDerivAt.comp y hLog).inner ℝ hLog
    convert h using 1
    ext w
    simp [hv,hsym (B w) v,two_mul,ContinuousLinearMap.comp_apply]
  have hpos : 0 < ⟪G x (Log y),Log y⟫_ℝ := by rwa [hv]
  have hs := hd.sqrt hpos.ne'
  unfold coordinateMetricSpeed
  convert hs using 1
  ext w
  simp only [hv,ContinuousLinearMap.smul_apply,ContinuousLinearMap.comp_apply,
    innerSL_apply,smul_eq_mul,map_smul,real_inner_smul_left]
  rw [← hpair (B w),hinv]
  field_simp [(Real.sqrt_pos.2 hp).ne']
  ring

/-- The right-inverse derivative follows from a local genuine inverse
equation, rather than from a separate pairing identity. -/
theorem metricLogGauss_inverse_derivative
    (Exp Log : E → E) (y v : E) (D B : E →L[ℝ] E)
    (hExp : HasFDerivAt Exp D v) (hLog : HasFDerivAt Log B y) (hv : Log y = v)
    (hlocal : ∀ᶠ z in 𝓝 y, Exp (Log z) = z) :
    ∀ w, D (B w) = w := by
  have hExp' : HasFDerivAt Exp D (Log y) := by rwa [hv]
  have hloc : (fun z : E => z) =ᶠ[𝓝 y] Exp ∘ Log := hlocal.mono (fun z hz => hz.symm)
  have hd := (hExp'.comp y hLog).congr_of_eventuallyEq hloc
  have he := hd.unique (hasFDerivAt_id y)
  intro w
  exact congrArg (fun A : E →L[ℝ] E => A w) he

/-- Along the coordinate metric spray the terminal vector normalized by
the initial radius is genuinely metric-unit. -/
theorem metricLogGauss_terminal_unit
    {G : E → E →L[ℝ] E} {U : Set E}
    (hU : IsOpen U) (hG : ContDiffOn ℝ ∞ G U)
    (hp : ∀ x ∈ U, ∀ v ≠ 0, 0 < ⟪G x v,v⟫_ℝ)
    (hsym : ∀ x ∈ U, ∀ v w, ⟪G x v,w⟫_ℝ = ⟪G x w,v⟫_ℝ)
    {J : Set ℝ} (hJ : IsOpen J) (hJc : Convex ℝ J)
    (h0 : (0:ℝ) ∈ J) (h1 : (1:ℝ) ∈ J)
    (γ T : ℝ → E) (hγ : ∀ t ∈ J, γ t ∈ U ∧ HasDerivAt γ (T t) t ∧
      HasDerivAt T (-metricSprayCoefficient G (γ t) (T t) (T t)) t)
    (hv : T 0 ≠ 0) :
    ⟪G (γ 1) ((coordinateMetricSpeed G (γ 0) (T 0))⁻¹ • T 1),
      (coordinateMetricSpeed G (γ 0) (T 0))⁻¹ • T 1⟫_ℝ = 1 := by
  let f : ℝ → ℝ := fun t => ⟪G (γ t) (T t),T t⟫_ℝ
  have hf : ∀ t ∈ J, HasDerivAt f 0 t := by
    intro t ht
    obtain ⟨hu,hx,hT⟩ := hγ t ht
    have hD := ((hG.contDiffAt (hU.mem_nhds hu)).differentiableAt (by simp)).hasFDerivAt
    exact hasDerivAt_metric_speed_zero hD hx hT (hsym _ hu)
      (diagonalKoszul_coordinateChristoffel (G (γ t)) _ _ (metric_inverse_spec _ (hp _ hu)))
  have hE := gauss_eq_affine_of_hasDerivAt_const hJ hJc 0 hf h0 h1
  have he : f 1 = f 0 := by simpa using hE
  have hpos : 0 < f 0 := hp _ (hγ 0 h0).1 _ hv
  change ⟪G (γ 1) ((√(f 0))⁻¹ • T 1),(√(f 0))⁻¹ • T 1⟫_ℝ = 1
  rw [map_smul,real_inner_smul_left,real_inner_smul_right,← mul_assoc]
  change (√(f 0))⁻¹ * (√(f 0))⁻¹ * f 1 = 1
  rw [he]
  have hs := Real.sq_sqrt hpos.le
  have hn := (Real.sqrt_pos.2 hpos).ne'
  field_simp [hn]

/-- The endpoint logarithmic radius has the terminal unit covector on the
actual inverse collar of the same exponential and signed smooth ray. -/
theorem metricLogGauss_actual_radius
    {G : E → E →L[ℝ] E} {U : Set E}
    (hU : IsOpen U) (hG : ContDiffOn ℝ ∞ G U)
    (hp : ∀ x ∈ U, ∀ v ≠ 0, 0 < ⟪G x v,v⟫_ℝ)
    (hsym : ∀ x ∈ U, ∀ v w, ⟪G x v,w⟫_ℝ = ⟪G x w,v⟫_ℝ)
    (W : Set (E × E)) (hW : IsOpen W)
    (Exp : E × E → E) (Ray : ℝ × (E × E) → E × E)
    (hRay : ContDiffOn ℝ ∞ Ray (Ioo (-2:ℝ) 2 ×ˢ W))
    (hFlow : ∀ z ∈ W, Ray (0,z) = z ∧
      (∀ t : ℝ, |t| ≤ 1 → scaleSprayVelocity t z ∈ W ∧
        (Ray (t,z)).1 = Exp (scaleSprayVelocity t z)) ∧
      ∀ t ∈ Ioo (-2:ℝ) 2, (Ray (t,z)).1 ∈ U ∧
        HasDerivAt (fun s : ℝ ↦ (Ray (s,z)).1) (Ray (t,z)).2 t ∧
        HasDerivAt (fun s : ℝ ↦ (Ray (s,z)).2)
          (-metricSprayCoefficient G (Ray (t,z)).1 (Ray (t,z)).2 (Ray (t,z)).2) t)
    (x v : E) (hxv : (x,v) ∈ W) (hx : x ∈ U) (hv : v ≠ 0)
    (Log : E → E) (D B : E →L[ℝ] E)
    (hExp : HasFDerivAt (fun z => Exp (x,z)) D v)
    (hLog : HasFDerivAt Log B (Exp (x,v))) (hval : Log (Exp (x,v)) = v)
    (hlocal : ∀ᶠ z in 𝓝 (Exp (x,v)), Exp (x,Log z) = z) :
    let y := Exp (x,v)
    let T := (coordinateMetricSpeed G x v)⁻¹ • (Ray (1,(x,v))).2
    HasFDerivAt (fun z => coordinateMetricSpeed G x (Log z)) (innerSL ℝ (G y T)) y ∧
      ⟪G y T,T⟫_ℝ = 1 := by
  have hpair := metricLogGauss_exp_pair hU hG hp hsym W hW Exp Ray hRay hFlow x v hxv hx D hExp
  have hinv := metricLogGauss_inverse_derivative (fun z => Exp (x,z)) Log
    (Exp (x,v)) v D B hExp hLog hval hlocal
  refine ⟨metricLogGauss_radius_differential G Log x (Exp (x,v)) v
    (Ray (1,(x,v))).2 D B hLog hval (hp x hx v hv) (hsym x hx) hpair hinv,?_⟩
  have hzero := (hFlow (x,v) hxv).1
  have hone : (Ray (1,(x,v))).1 = Exp (x,v) := by
    simpa [scaleSprayVelocity] using ((hFlow (x,v) hxv).2.1 1 (by norm_num)).2
  have hs := metricLogGauss_terminal_unit hU hG hp hsym isOpen_Ioo
    (convex_Ioo (-2:ℝ) 2) (by norm_num) (by norm_num)
    (fun t => (Ray (t,(x,v))).1) (fun t => (Ray (t,(x,v))).2)
    ((hFlow (x,v) hxv).2.2) (by simpa [hzero] using hv)
  simpa [hzero,hone] using hs

end Falconer
