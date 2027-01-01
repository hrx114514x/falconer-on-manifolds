import Falconer.MetricLocalExp
import Falconer.KoszulGauss

/-! Identifying the scaled ambient normal chart with actual signed coordinate
geodesics, and conservation of unit speed for their physical parametrization. -/

open Set
open scoped ContDiff InnerProductSpace
namespace Falconer

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E]

omit [CompleteSpace E] in
theorem smul_ambientNormalChart_eq_metricRay
    (G : E → E →L[ℝ] E) (Exp : E × E → E) (Ray : ℝ × (E × E) → E × E)
    (hE : ContDiff ℝ ∞ Exp) (hzero : ∀ x, Exp (x,0) = x)
    (e : ℝ) (q u : E) :
    let a := radialNormalize q
    let p := e • ambientNormalFoot a u
    let t := e * ambientNormalTime a u
    let n := movingMetricNormal (G p).inverse a
    (Ray (t,(p,n))).1 = Exp (scaleSprayVelocity t (p,n)) →
      e • ambientNormalChart Exp (fun x ↦ (G x).inverse) ((e,q),u) =
        (Ray (t,(p,n))).1 := by
  dsimp only
  intro h
  rw [h, smul_ambientNormalChart_eq Exp (fun x ↦ (G x).inverse) hE hzero]
  simp only [scaleSprayVelocity, smul_smul]

omit [FiniteDimensional ℝ E] in
/-- Small velocities are admissible in the common flow domain. Rescale
time back to physical units so the initial velocity is exactly the chosen normal. -/
theorem hasDerivAt_metricRay_physical {G : E → E →L[ℝ] E}
    {c : ℝ → E × E} {ρ t : ℝ} (hρ : ρ ≠ 0) {p n : E}
    (h0 : c 0 = (p,ρ • n))
    (h : HasDerivAt c (metricSprayField G (c (ρ⁻¹*t))) (ρ⁻¹*t)) :
    let R := fun s : ℝ ↦ scaleSprayVelocity ρ⁻¹ (c (ρ⁻¹*s))
    R 0 = (p,n) ∧ HasDerivAt R (metricSprayField G (R t)) t := by
  dsimp only
  refine ⟨?_,hasDerivAt_metricSpray_rescale G h⟩
  simp [h0, scaleSprayVelocity, smul_smul, hρ]

omit [CompleteSpace E] [FiniteDimensional ℝ E] in
/-- In the same physical parametrization, the extended Exp and rescaled
flow give the identical point at signed times with magnitude at most ρ. -/
theorem metricRay_physical_eq_exp (Exp : E × E → E) (c : ℝ → E × E)
    {ρ t : ℝ} (hρ : 0 < ρ) (ht : |t| ≤ ρ) (p n : E)
    (hc : ∀ s : ℝ, |s| ≤ 1 → (c s).1 = Exp (p,s • (ρ • n))) :
    (scaleSprayVelocity ρ⁻¹ (c (ρ⁻¹*t))).1 = Exp (p,t • n) := by
  have hs : |ρ⁻¹*t| ≤ 1 := by
    rw [mul_comm, ← div_eq_mul_inv, abs_div, abs_of_pos hρ,div_le_iff₀ hρ, one_mul]
    exact ht
  have he : (ρ⁻¹*t)*ρ = t := by
    rw [mul_comm ρ⁻¹ t,mul_assoc,inv_mul_cancel₀ hρ.ne',mul_one]
  simpa only [scaleSprayVelocity,smul_smul,he] using hc _ hs

noncomputable def physicalMetricRay (ρ : ℝ) (Ray : ℝ × (E × E) → E × E)
    (z : ℝ × (E × E)) : E × E :=
  scaleSprayVelocity ρ⁻¹ (Ray (ρ⁻¹*z.1,scaleSprayVelocity ρ z.2))

omit [CompleteSpace E] [FiniteDimensional ℝ E] in
/-- Smooth dependence of the rescaled physical ray on both foot and initial
velocity, on the same signed time interval for all admissible initial data. -/
theorem contDiffOn_physicalMetricRay {ρ : ℝ} (hρ : 0 < ρ)
    {Ray : ℝ × (E × E) → E × E} {W : Set (E × E)}
    (hR : ContDiffOn ℝ ∞ Ray (Ioo (-2:ℝ) 2 ×ˢ W)) :
    ContDiffOn ℝ ∞ (physicalMetricRay ρ Ray)
      (Ioo (-2*ρ) (2*ρ) ×ˢ ((scaleSprayVelocity ρ) ⁻¹' W)) := by
  let arg : ℝ × (E × E) → ℝ × (E × E) :=
    fun z ↦ (ρ⁻¹*z.1,scaleSprayVelocity ρ z.2)
  let S := Ioo (-2*ρ) (2*ρ) ×ˢ ((scaleSprayVelocity ρ : E × E → E × E) ⁻¹' W)
  have ha : ContDiff ℝ ∞ arg :=
    (contDiff_const.mul contDiff_fst).prodMk
      (contDiff_snd.fst.prodMk (contDiff_snd.snd.const_smul _))
  have hm : MapsTo arg S (Ioo (-2:ℝ) 2 ×ˢ W) := by
    rintro ⟨t,z⟩ hz
    have ht : t ∈ Ioo (-2*ρ) (2*ρ) := hz.1
    refine ⟨?_,hz.2⟩
    change ρ⁻¹*t ∈ Ioo (-2:ℝ) 2
    rw [mul_comm,← div_eq_mul_inv]
    exact ⟨(lt_div_iff₀ hρ).2 ht.1,(div_lt_iff₀ hρ).2 ht.2⟩
  have h := hR.comp ha.contDiffOn hm
  exact h.fst.prodMk (h.snd.const_smul _)

omit [CompleteSpace E] [FiniteDimensional ℝ E] in
theorem metricPhysicalRay_eq_exp (Exp : E × E → E)
    (Ray : ℝ × (E × E) → E × E) {ρ t : ℝ} (hρ : 0 < ρ) (ht : |t| ≤ ρ) (p n : E)
    (hscale : ∀ s : ℝ, |s| ≤ 1 →
      (Ray (s,(p,ρ • n))).1 = Exp (scaleSprayVelocity s (p,ρ • n))) :
    (physicalMetricRay ρ Ray (t,(p,n))).1 = Exp (p,t • n) :=
  metricRay_physical_eq_exp Exp (fun s ↦ Ray (s,(p,ρ • n))) hρ ht p n hscale

omit [FiniteDimensional ℝ E] in
theorem metricPhysicalRay_ode
    {G : E → E →L[ℝ] E} {U : Set E} {Ray : ℝ × (E × E) → E × E}
    {ρ : ℝ} (hρ : 0 < ρ) (p n : E)
    (hzero : Ray (0,(p,ρ • n)) = (p,ρ • n))
    (hflow : ∀ s ∈ Ioo (-2:ℝ) 2, (Ray (s,(p,ρ • n))).1 ∈ U ∧
      HasDerivAt (fun r ↦ (Ray (r,(p,ρ • n))).1) (Ray (s,(p,ρ • n))).2 s ∧
      HasDerivAt (fun r ↦ (Ray (r,(p,ρ • n))).2)
        (-metricSprayCoefficient G (Ray (s,(p,ρ • n))).1
          (Ray (s,(p,ρ • n))).2 (Ray (s,(p,ρ • n))).2) s) :
    let c := fun t : ℝ ↦ physicalMetricRay ρ Ray (t,(p,n))
    c 0 = (p,n) ∧ ∀ t ∈ Ioo (-2*ρ) (2*ρ), (c t).1 ∈ U ∧
      HasDerivAt (fun r ↦ (c r).1) (c t).2 t ∧ HasDerivAt (fun r ↦ (c r).2)
        (-metricSprayCoefficient G (c t).1 (c t).2 (c t).2) t := by
  dsimp only
  refine ⟨?_,?_⟩
  · simp [physicalMetricRay,scaleSprayVelocity,hzero,smul_smul,hρ.ne']
  · intro t ht
    have hts : ρ⁻¹*t ∈ Ioo (-2:ℝ) 2 := by
      rw [mul_comm,← div_eq_mul_inv]
      exact ⟨(lt_div_iff₀ hρ).2 ht.1,(div_lt_iff₀ hρ).2 ht.2⟩
    obtain ⟨hu,hx,hv⟩ := hflow _ hts
    have h := hasDerivAt_metricSpray_rescale G
      (c := fun r ↦ Ray (r,(p,ρ • n))) (σ := ρ⁻¹) (t := t)
      (by simpa only [metricSprayField,Prod.eta] using hx.prodMk hv)
    exact ⟨hu,(ContinuousLinearMap.fst ℝ E E).hasFDerivAt.comp_hasDerivAt t h,
      (ContinuousLinearMap.snd ℝ E E).hasFDerivAt.comp_hasDerivAt t h⟩

theorem metricRay_speedSq_eq_initial
    {G : E → E →L[ℝ] E} {U : Set E}
    (hU : IsOpen U) (hG : ContDiffOn ℝ ∞ G U)
    (hp : ∀ x ∈ U, ∀ v ≠ 0, 0 < ⟪G x v,v⟫_ℝ)
    (hs : ∀ x ∈ U, ∀ v w, ⟪G x v,w⟫_ℝ = ⟪G x w,v⟫_ℝ)
    {I : Set ℝ} (hi : IsOpen I) (hc : Convex ℝ I) (h0 : (0:ℝ) ∈ I)
    {x T : ℝ → E}
    (hflow : ∀ t ∈ I, x t ∈ U ∧ HasDerivAt x (T t) t ∧
        HasDerivAt T (-metricSprayCoefficient G (x t) (T t) (T t)) t) :
    EqOn (fun t ↦ ⟪G (x t) (T t), T t⟫_ℝ) (fun _ ↦ ⟪G (x 0) (T 0), T 0⟫_ℝ) I := by
  have H (t : ℝ) (ht : t ∈ I) :
      HasDerivAt (fun t ↦ ⟪G (x t) (T t), T t⟫_ℝ) 0 t := by
    obtain ⟨hx,hx',hT'⟩ := hflow t ht
    have hD : HasFDerivAt G (fderiv ℝ G (x t)) (x t) :=
      ((hG.contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)).hasFDerivAt
    exact hasDerivAt_metric_speed_zero hD hx' hT' (hs _ hx)
      (diagonalKoszul_coordinateChristoffel (G (x t)) (G (x t)).inverse _
        (metric_inverse_spec _ (hp _ hx)))
  intro t ht
  simpa using (gauss_eq_affine_of_hasDerivAt_const hi hc 0 H h0) ht

theorem metricNormalRay_unit
    {G : E → E →L[ℝ] E} {U : Set E}
    (hU : IsOpen U) (hG : ContDiffOn ℝ ∞ G U)
    (hp : ∀ x ∈ U, ∀ v ≠ 0, 0 < ⟪G x v,v⟫_ℝ)
    (hs : ∀ x ∈ U, ∀ v w, ⟪G x v,w⟫_ℝ = ⟪G x w,v⟫_ℝ)
    {I : Set ℝ} (hi : IsOpen I) (hc : Convex ℝ I) (h0 : (0:ℝ) ∈ I)
    {x T : ℝ → E} {a : E} (ha : a ≠ 0)
    (hinit : T 0 = movingMetricNormal (G (x 0)).inverse a)
    (hflow : ∀ t ∈ I, x t ∈ U ∧ HasDerivAt x (T t) t ∧
        HasDerivAt T (-metricSprayCoefficient G (x t) (T t) (T t)) t) :
    ∀ t ∈ I, ⟪G (x t) (T t), T t⟫_ℝ = 1 := by
  intro t ht
  have he := metricRay_speedSq_eq_initial hU hG hp hs hi hc h0 hflow ht
  have hpos := hp _ (hflow 0 h0).1
  change ⟪G (x t) (T t),T t⟫_ℝ = ⟪G (x 0) (T 0),T 0⟫_ℝ at he
  rw [he,hinit]
  exact movingMetricNormal_unit _ _ _ (metric_inverse_spec _ hpos a) (metric_inverse_pos _ hpos ha)

end Falconer
