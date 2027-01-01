import Falconer.MetricLogCollar
import Falconer.MetricLogGauss
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-! The true joint inverse of the local signed metric exponential supplies
one continuous nonnegative radial coordinate, differentiable off zero with a
unit metric terminal covector, and the radial path of exactly its cost. -/
open Set Filter MeasureTheory
open scoped InnerProductSpace ContDiff Topology
namespace Falconer

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] [FiniteDimensional ℝ E]

/-- The actual metric spray preserves speed, even for the zero ray. -/
theorem metricLogRadius_ray_cost
    {G : E → E →L[ℝ] E} {U : Set E}
    (hU : IsOpen U) (hG : ContDiffOn ℝ ∞ G U)
    (hp : ∀ x ∈ U, ∀ v ≠ 0, 0 < ⟪G x v,v⟫_ℝ)
    (hsym : ∀ x ∈ U, ∀ v w, ⟪G x v,w⟫_ℝ = ⟪G x w,v⟫_ℝ)
    (γ vel : ℝ → E)
    (hflow : ∀ t ∈ Ioo (-2:ℝ) 2, γ t ∈ U ∧ HasDerivAt γ (vel t) t ∧
      HasDerivAt vel (-metricSprayCoefficient G (γ t) (vel t) (vel t)) t) :
    (∫ t in (0:ℝ)..1, coordinateMetricSpeed G (γ t) (deriv γ t)) =
      coordinateMetricSpeed G (γ 0) (vel 0) := by
  let f : ℝ → ℝ := fun t => ⟪G (γ t) (vel t),vel t⟫_ℝ
  have hf : ∀ t ∈ Ioo (-2:ℝ) 2, HasDerivAt f 0 t := by
    intro t ht
    obtain ⟨hu,hx,hT⟩ := hflow t ht
    have hD := ((hG.contDiffAt (hU.mem_nhds hu)).differentiableAt (by simp)).hasFDerivAt
    exact hasDerivAt_metric_speed_zero hD hx hT (hsym _ hu)
      (diagonalKoszul_coordinateChristoffel (G (γ t)) _ _ (metric_inverse_spec _ (hp _ hu)))
  have hE := gauss_eq_affine_of_hasDerivAt_const isOpen_Ioo (convex_Ioo (-2:ℝ) 2) 0 hf
      (by norm_num : (0:ℝ) ∈ Ioo (-2:ℝ) 2)
  have hi : ∀ t ∈ uIcc (0:ℝ) 1, coordinateMetricSpeed G (γ t) (deriv γ t) =
      coordinateMetricSpeed G (γ 0) (vel 0) := by
    intro t ht
    rw [uIcc_of_le zero_le_one] at ht
    have ht' : t ∈ Ioo (-2:ℝ) 2 := ⟨by linarith [ht.1],by linarith [ht.2]⟩
    rw [(hflow t ht').2.1.deriv]
    have he : f t = f 0 := by simpa using hE ht'
    exact congrArg Real.sqrt he
  rw [intervalIntegral.integral_congr hi, intervalIntegral.integral_const]
  simp

/-- A genuine diagonal collar with one log, one smooth ray, and its
positive radial coordinate. Off the singular zero set the unit covector
is derived from the actual metric spray via Gauss. -/
theorem exists_metricLog_radius_collar
    {G : E → E →L[ℝ] E} {U : Set E}
    (hU : IsOpen U) (hG : ContDiffOn ℝ ∞ G U)
    (hp : ∀ x ∈ U, ∀ v ≠ 0, 0 < ⟪G x v,v⟫_ℝ)
    (hsym : ∀ x ∈ U, ∀ v w, ⟪G x v,w⟫_ℝ = ⟪G x w,v⟫_ℝ)
    (x₀ : E) (hx : x₀ ∈ U) :
    ∃ S T : Set (E × E), IsOpen S ∧ IsOpen T ∧ (x₀,0) ∈ S ∧ (x₀,x₀) ∈ T ∧
      ∃ Exp Log : E × E → E, ∃ Ray : ℝ × (E × E) → E × E,
        ContDiffOn ℝ ∞ Exp S ∧ ContDiffOn ℝ ∞ Log T ∧
        ContDiffOn ℝ ∞ Ray (Ioo (-2:ℝ) 2 ×ˢ S) ∧
        (∀ p ∈ T, (p.1,Log p) ∈ S ∧ Exp (p.1,Log p) = p.2) ∧
        (∀ z ∈ S, (z.1,Exp z) ∈ T ∧ Log (z.1,Exp z) = z.2) ∧
        (∀ x, (x,0) ∈ S → Exp (x,0) = x) ∧
        (∀ z ∈ S, ∀ t, |t| ≤ 1 → (Ray (t,z)).1 = Exp (scaleSprayVelocity t z)) ∧
        let φ : E × E → ℝ := fun p => coordinateMetricSpeed G p.1 (Log p)
        let V : E × E → E := fun p => (φ p)⁻¹ • (Ray (1,(p.1,Log p))).2
        ContinuousOn φ T ∧ (∀ p, 0 ≤ φ p) ∧ φ (x₀,x₀) = 0 ∧
        (∀ x y, (x,y) ∈ T → φ (x,y) ≠ 0 →
          HasFDerivAt (fun z => φ (x,z)) (innerSL ℝ (G y (V (x,y)))) y ∧
          ⟪G y (V (x,y)),V (x,y)⟫_ℝ = 1) ∧
        ∀ x y, (x,y) ∈ T →
          let γ := fun t : ℝ => (Ray (t,(x,Log (x,y)))).1
          γ 0 = x ∧ γ 1 = y ∧
          (∀ t ∈ Icc (0:ℝ) 1, γ t ∈ U ∧ ContDiffAt ℝ 1 γ t) ∧
          (∫ t in (0:ℝ)..1, coordinateMetricSpeed G (γ t) (deriv γ t)) = φ (x,y) := by
  obtain ⟨W,hW,hW0,Exp,Ray,hExp,hRay,hjet,hFlow⟩ :=
    exists_smooth_metricLocalExp_signed hU hG hp hx
  obtain ⟨S,T,hS,hT,hS0,hT0,hSW,Log,hL,hr,hl⟩ :=
    metricEndpoint_inverse_collar Exp W hW hExp hjet x₀ hW0
  have h0 : (0:ℝ) ∈ Ioo (-2:ℝ) 2 := by norm_num
  have h1 : (1:ℝ) ∈ Ioo (-2:ℝ) 2 := by norm_num
  have hbase (p : E × E) (hp' : p ∈ T) : p.1 ∈ U := by
    have h := hFlow (p.1,Log p) (hSW (hr p hp').1)
    simpa [h.1] using (h.2.2 0 h0).1
  let φ : E × E → ℝ := fun p => coordinateMetricSpeed G p.1 (Log p)
  have hφ : ContinuousOn φ T :=
    ((((hG.continuousOn.comp continuous_fst.continuousOn hbase).clm_apply
      hL.continuousOn).inner hL.continuousOn)).sqrt
  have hLog0 : Log (x₀,x₀) = 0 := by
    simpa [(hjet x₀ hW0).1] using (hl (x₀,0) hS0).2
  refine ⟨S,T,hS,hT,hS0,hT0,Exp,Log,Ray,hExp.mono hSW,hL,
    hRay.mono (fun p h => ⟨h.1,hSW h.2⟩),hr,hl,
    (fun x hx => (hjet x (hSW hx)).1),
    (fun z hz t ht => ((hFlow z (hSW hz)).2.1 t ht).2),hφ,
    (fun _ => Real.sqrt_nonneg _),?_,?_,?_⟩
  · simp [φ,coordinateMetricSpeed,hLog0]
  · intro x y hxy hnon
    let v := Log (x,y)
    have hv : v ≠ 0 := by
      intro h
      exact hnon (by simp [φ,coordinateMetricSpeed,v,h])
    have hvS : (x,v) ∈ S := (hr (x,y) hxy).1
    have hEy : Exp (x,v) = y := (hr (x,y) hxy).2
    have hpin (z : E) : ContDiffAt ℝ ∞ (fun w : E => (x,w)) z :=
      (contDiff_const.prodMk contDiff_id).contDiffAt
    have hE : DifferentiableAt ℝ (fun z => Exp (x,z)) v :=
      ((hExp.contDiffAt (hW.mem_nhds (hSW hvS))).comp v (hpin v)).differentiableAt (by simp)
    have hL' : DifferentiableAt ℝ (fun z => Log (x,z)) y :=
      ((hL.contDiffAt (hT.mem_nhds hxy)).comp y (hpin y)).differentiableAt (by simp)
    have hloc : ∀ᶠ z in 𝓝 y, Exp (x,Log (x,z)) = z := by
      have hcont : Continuous (fun z : E => (x,z)) := continuous_const.prodMk continuous_id
      filter_upwards [hcont.continuousAt.eventually_mem (hT.mem_nhds hxy)] with z hz
      exact (hr (x,z) hz).2
    have hh := metricLogGauss_actual_radius hU hG hp hsym W hW Exp Ray hRay hFlow
      x v (hSW hvS) (hbase (x,y) hxy) hv (fun z => Log (x,z)) _ _ hE.hasFDerivAt
      (hEy.symm ▸ hL'.hasFDerivAt) (by rw [hEy]) (hEy.symm ▸ hloc)
    rw [hEy] at hh
    exact hh
  · intro x y hxy
    let v := Log (x,y)
    have hvS : (x,v) ∈ W := hSW (hr (x,y) hxy).1
    obtain ⟨hzero,hscale,hflow⟩ := hFlow (x,v) hvS
    let γ : ℝ → E := fun t => (Ray (t,(x,v))).1
    have hγ0 : γ 0 = x := congrArg Prod.fst hzero
    have hγ1 : γ 1 = y := by
      have h := (hscale 1 (by norm_num)).2
      exact (show γ 1 = Exp (x,v) by simpa [γ,scaleSprayVelocity] using h).trans (hr (x,y) hxy).2
    refine ⟨hγ0,hγ1,?_,?_⟩
    · intro t ht
      have ht' : t ∈ Ioo (-2:ℝ) 2 := ⟨by linarith [ht.1],by linarith [ht.2]⟩
      refine ⟨(hflow t ht').1,?_⟩
      have ha : ContDiffAt ℝ ∞ (fun s : ℝ => (s,(x,v))) t :=
        (contDiff_id.prodMk contDiff_const).contDiffAt
      exact ((hRay.contDiffAt ((isOpen_Ioo.prod hW).mem_nhds ⟨ht',hvS⟩)).comp t ha).fst.of_le (by
        exact WithTop.coe_le_coe.mpr (show (1:ℕ∞) ≤ ⊤ from le_top))
    · have hc := metricLogRadius_ray_cost hU hG hp hsym γ (fun t => (Ray (t,(x,v))).2) hflow
      simpa [hγ0,hzero,φ,v] using hc

end Falconer
